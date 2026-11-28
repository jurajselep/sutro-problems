from pathlib import Path

path = Path('work/compound.cpp')
source = path.read_text()
source = '#include <cstring>\n' + source
source = source.replace('int main(int argc, char** argv) {', '''
// Only initialized program bytes enter the state fingerprint.
uint64_t physical_signature(const ConcreteProg& p) {
    uint64_t h = p.n_ops;
    auto scan = [&](const void* data, size_t size) {
        auto bytes = static_cast<const unsigned char*>(data);
        while (size >= 8) {
            uint64_t word;
            std::memcpy(&word, bytes, 8);
            h = (h ^ word) * 0x9e3779b185ebca87ULL;
            h ^= h >> 29;
            bytes += 8;
            size -= 8;
        }
        for (size_t i = 0; i < size; ++i) h = (h ^ bytes[i]) * 1099511628211ULL;
    };
    scan(p.in_addr, sizeof p.in_addr);
    scan(p.ops, p.n_ops * sizeof p.ops[0]);
    scan(p.out_addr, sizeof p.out_addr);
    return h;
}

int main(int argc, char** argv) {''')
source = source.replace('if (argc != 6)', 'if (argc != 7)')
source = source.replace('    std::cout << "seed cost="', '    std::cout << "seed=" << argv[2] << " sector=" << argv[6] << " mode=" << argv[5] << " cost="')
source = source.replace('    int min_copies = trace.n_copies,', '''
    uint64_t moves = 0, compounds = 0, repeats = 0, repacks = 0, full_checks = 1;
    std::unordered_set<uint64_t> screened;
    screened.insert(physical_signature(initial));
    int min_copies = trace.n_copies,''')
source = source.replace('        const auto phase = step % 60000;', '        ++compounds;\n        const auto phase = step % 60000;')
source = source.replace('        const int depth = rng.bounded(7) == 0 ? rng.range(2, 5) : 1;',
'''        const bool paired = mode == 4 && rng.bounded(5) == 0;
        const int depth = paired ? 3 : (rng.bounded(7) == 0 ? rng.range(2, 5) : 1);''')
source = source.replace('            if (!propose(proposed, next_trace, rng, mode)) continue;',
'''            ++moves;
            bool realized;
            if (paired && sub == 0) realized = mut_semantic_block(proposed, next_trace, rng);
            else if (paired && sub == 1) realized = mut_restage(proposed, next_trace, rng);
            else realized = propose(proposed, next_trace, rng, mode);
            if (!realized) continue;''')
source = source.replace('            ++valid;', '''            ++valid;
            if (!screened.insert(physical_signature(proposed)).second) ++repeats;''')
source = source.replace('            reroute_to_cheapest_replicas(candidate);', '            ++repacks;\n            reroute_to_cheapest_replicas(candidate);')
source = source.replace('        if (score_4x4_exact(ir)', '        ++full_checks;\n        if (score_4x4_exact(ir)')
source = source.replace('    const double dt = elapsed();','''
    if (score_4x4_exact(emit_concrete_ir(best)) != best_cost) return 7;
    ++full_checks;
    std::ofstream(std::string(argv[4]) + "-best.ir") << emit_concrete_ir(best);
    const double dt = elapsed();''')
source = source.replace(' << " valid_per_second="', ''' << " attempted_moves=" << moves << " compounds=" << compounds
              << " repeated_states=" << repeats << " unique_screens=" << valid - repeats
              << " unique_per_second=" << (valid - repeats) / dt
              << " repacks=" << repacks << " native_full_checks=" << full_checks << " best=" << best_cost
              << " valid_per_second="''')
path.write_text(source)
