from pathlib import Path

source = Path('work/paired.cpp').read_text()
source = source.replace(
    '    int min_copies = trace.n_copies,',
    '''    struct Basin { ConcreteProg program; int cost; };
    std::vector<Basin> basins;
    basins.reserve(32);
    basins.push_back({initial, cost});
    uint64_t basin_restarts = 0;
    int min_copies = trace.n_copies,''')
source = source.replace(
    '''            current = best;
            cost = best_cost;
            build_trace_info(current, trace);
''',
    '''            if (step && rng.bounded(3) && basins.size() > 1) {
                const auto& basin = basins[rng.bounded(basins.size())];
                current = basin.program;
                cost = basin.cost;
                ++basin_restarts;
            } else {
                current = best;
                cost = best_cost;
            }
            if (!build_trace_info(current, trace)) return 8;
''')
source = source.replace(
    '        double temperature = phase < 35000 ? 0.0 :\n            (mode == 0 ? 0.55 : 1.15) * (60000 - phase) / 25000.0;',
    '''        const double temperature = phase < 28000 ? 0.0 :
            1.65 * (60000 - phase) / 32000.0;''')
source = source.replace(
    '        const bool paired = mode == 5 && rng.bounded(4) == 0;',
    '''        const auto compound_type = rng.bounded(8);
        const bool paired = compound_type < 2;
        const bool block_then_route = compound_type == 2;''')
source = source.replace('const int depth = paired ? 3', 'const int depth = (paired || block_then_route) ? 3')
source = source.replace(
    '            else realized = propose(proposed, next_trace, rng, mode);',
    '''            else if (block_then_route && sub == 0)
                realized = mut_semantic_block(proposed, next_trace, rng);
            else if (block_then_route && sub == 1)
                realized = mut_restage(proposed, next_trace, rng);
            else realized = propose(proposed, next_trace, rng, mode);''')
source = source.replace(
    '        if (cost >= distinct_cost && pool_sizes[cost] >= 128) continue;',
    '''        if (cost > best_cost + 2) continue;
        if (cost >= distinct_cost && pool_sizes[cost] >= 1024) continue;''')
source = source.replace(
    '        saved.insert(sig);',
    '''        if (basins.size() < 32) basins.push_back({current, cost});
        else {
            auto& replaced = basins[rng.bounded(basins.size())];
            if (cost <= replaced.cost || rng.bounded(8) == 0) replaced = {current, cost};
        }
        saved.insert(sig);''')
source = source.replace(
    ' << " repacks=" << repacks',
    ' << " basin_restarts=" << basin_restarts << " repacks=" << repacks')
Path('work/restart.cpp').write_text(source)
