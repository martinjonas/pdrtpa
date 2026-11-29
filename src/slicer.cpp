#include "slicer.hpp"
#include <algorithm>
#include <cassert>
#include <optional>

cone_slicer::cone_slicer( const cnf_formula& formula, std::function< int( variable ) > rank,
                          double max_ratio, std::size_t max_cached ) :
    _rank{ std::move( rank ) }, _max_ratio{ max_ratio }, _max_cached{ max_cached }
{
    auto start = true;
    auto owner = std::optional< variable >{};
    auto owner_rank = 0;
    auto owner_ties = 0;

    for ( const auto lit : formula.literals() )
    {
        if ( start )
        {
            _clause_begin.push_back( _literals.size() );
            start = false;
            owner.reset();
            owner_rank = 0;
            owner_ties = 0;
        }

        _literals.push_back( lit );

        if ( lit == literal::separator )
        {
            // A clause over free variables only would constrain them, and
            // the relation would not be total. Two variables of the highest
            // rank would make the owner ambiguous.
            assert( owner.has_value() );
            assert( owner_ties == 0 );

            const auto id = static_cast< std::size_t >( owner->id() );

            if ( _owned.size() <= id )
                _owned.resize( id + 1 );

            _owned[ id ].push_back( static_cast< int >( _clause_begin.size() - 1 ) );
            start = true;
            continue;
        }

        const auto r = _rank( lit.var() );

        // Two different variables of the same positive rank in one clause
        // would make the owner ambiguous.
        // Count the variables of the highest rank, which must be unique at
        // the end of the clause for the owner to be well defined.
        if ( r > 0 && r == owner_rank && owner != lit.var() )
            ++owner_ties;

        if ( r > owner_rank )
        {
            owner = lit.var();
            owner_rank = r;
            owner_ties = 0;
        }
    }
}

void cone_slicer::set_constraints( const cnf_formula& constraints )
{
    _constraints.clear();
    _constraint_vars.clear();

    auto clause = std::vector< literal >{};

    for ( const auto lit : constraints.literals() )
    {
        if ( lit == literal::separator )
        {
            _constraints.push_back( clause );
            clause.clear();
            continue;
        }

        clause.push_back( lit );
        _constraint_vars.push_back( lit.var().id() );
    }

    std::ranges::sort( _constraint_vars );
    _constraint_vars.erase( std::ranges::unique( _constraint_vars ).begin(), _constraint_vars.end() );
    _cache.clear();
}

auto cone_slicer::get( std::span< const variable > roots ) -> slice*
{
    auto key = std::vector< int >{};
    key.reserve( roots.size() );

    for ( const auto var : roots )
        key.push_back( var.id() );

    std::ranges::sort( key );
    key.erase( std::ranges::unique( key ).begin(), key.end() );

    if ( const auto it = _cache.find( key ); it != _cache.end() )
    {
        ++stats.hits;
        return it->second.get();
    }

    const auto start = std::chrono::steady_clock::now();

    if ( _cache.size() >= _max_cached )
        _cache.clear();

    // Breadth-first search through defined variables.
    auto in_cone = std::vector< bool >( _clause_begin.size(), false );
    auto seen = std::vector< bool >( _owned.size(), false );
    auto queue = std::vector< int >{};
    auto clauses = std::vector< int >{};
    const auto limit = static_cast< std::size_t >( _max_ratio * static_cast< double >( _clause_begin.size() ) );

    auto seeds = key;
    seeds.insert( seeds.end(), _constraint_vars.begin(), _constraint_vars.end() );

    for ( const auto id : seeds )
    {
        if ( static_cast< std::size_t >( id ) < seen.size() && !seen[ id ] )
        {
            seen[ id ] = true;
            queue.push_back( id );
        }
    }

    auto too_large = false;

    while ( !queue.empty() && !too_large )
    {
        const auto id = queue.back();
        queue.pop_back();

        for ( const auto c : _owned[ id ] )
        {
            if ( in_cone[ c ] )
                continue;

            in_cone[ c ] = true;
            clauses.push_back( c );

            if ( clauses.size() > limit )
            {
                too_large = true;
                break;
            }

            for ( auto i = _clause_begin[ c ]; _literals[ i ] != literal::separator; ++i )
            {
                const auto var = _literals[ i ].var();
                const auto vid = var.id();

                if ( static_cast< std::size_t >( vid ) >= seen.size() || seen[ vid ] )
                    continue;

                seen[ vid ] = true;

                // Free variables own no clauses, so there is nothing to
                // expand. Defined variables bring in their definitions.
                if ( _rank( var ) > 0 )
                    queue.push_back( vid );
            }
        }
    }

    if ( too_large )
    {
        ++stats.too_large;
        stats.build_time += std::chrono::duration< double >( std::chrono::steady_clock::now() - start ).count();
        return _cache.emplace( std::move( key ), nullptr ).first->second.get();
    }

    auto result = std::make_unique< slice >();

    std::ranges::sort( clauses );

    for ( const auto c : clauses )
        for ( auto i = _clause_begin[ c ]; _literals[ i ] != literal::separator; ++i )
            result->vars.push_back( _literals[ i ].var().id() );

    // Roots without any clause, and the variables of the constraints, are
    // still part of the slice.
    for ( const auto id : key )
        result->vars.push_back( id );
    for ( const auto id : _constraint_vars )
        result->vars.push_back( id );

    std::ranges::sort( result->vars );
    result->vars.erase( std::ranges::unique( result->vars ).begin(), result->vars.end() );

    auto formula = cnf_formula{};
    auto clause = std::vector< literal >{};

    for ( const auto c : clauses )
    {
        clause.clear();

        for ( auto i = _clause_begin[ c ]; _literals[ i ] != literal::separator; ++i )
            clause.push_back( *result->to_local( _literals[ i ] ) );

        formula.add_clause( clause );
    }

    for ( const auto& constraint : _constraints )
    {
        clause.clear();

        for ( const auto lit : constraint )
            clause.push_back( *result->to_local( lit ) );

        formula.add_clause( clause );
    }

    result->clauses = clauses.size();
    result->slv.assert_formula( formula );

    ++stats.builds;
    stats.build_time += std::chrono::duration< double >( std::chrono::steady_clock::now() - start ).count();

    return _cache.emplace( std::move( key ), std::move( result ) ).first->second.get();
}
