from pathlib import Path

source = Path('work/compound.cpp').read_text()
source = source.replace(
    'bool mut_restage(ConcreteProg& p, const TraceInfo& ti, Rng& rng) {',
    'bool mut_restage(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int owner = -1) {')
source = source.replace(
    'if (ti.nreads[v] >= 2 && ADDR_COST[ti.phys_addr[v]] >= 2)',
    'if ((owner < 0 || ti.sem_tag[v] == owner) && ti.nreads[v] >= 2 && ADDR_COST[ti.phys_addr[v]] >= 2)')
source = source.replace(
    'if (nodes[k].kind == OP_COPY) copies[count++] = k;',
    'if (nodes[k].kind == OP_COPY && (owner < 0 || ti.sem_tag[k + 32] == owner))\n'
    '                copies[count++] = k;')

source = source.replace('int main(int argc, char** argv) {', '''
// The SSA producer and tier determine the priced route. Ignore permutations of
// physical cells within each tier and swaps of commutative operand positions.
uint64_t tier_route_signature(const ConcreteProg& p) {
    uint64_t h = p.n_ops;
    auto combine = [&](uint64_t item) {
        h = (h ^ item) * 0x9e3779b185ebca87ULL;
        h ^= h >> 29;
    };
    int producer[64]{};
    for (int i = 0; i < 32; ++i) {
        producer[p.in_addr[i]] = i + 1;
        combine(ADDR_COST[p.in_addr[i]]);
    }
    for (int i = 0; i < p.n_ops; ++i) {
        const auto& op = p.ops[i];
        int left = producer[op.s1], right = op.kind == OP_COPY ? 0 : producer[op.s2];
        if (left > right) std::swap(left, right);
        combine(left | (right << 8) | (op.kind << 16) | (ADDR_COST[op.dst] << 18));
        producer[op.dst] = i + 33;
    }
    for (const auto addr : p.out_addr) combine(producer[addr]);
    return h;
}

int main(int argc, char** argv) {''')
source = source.replace('    std::unordered_set<uint64_t> screened;',
'''    std::unordered_set<uint64_t> screened, accepted_states;
    accepted_states.insert(tier_route_signature(initial));
    uint64_t accepted_repeats = 0, targeted_moves = 0;''')
source = source.replace('screened.insert(physical_signature(', 'screened.insert(tier_route_signature(')
source = source.replace(
    '        const bool paired = mode == 4 && rng.bounded(5) == 0;\n',
    '''        const bool paired = mode == 5 && rng.bounded(4) == 0;
        int owners[2] = {-1, -1};
        if (paired) {
            int index = rng.bounded(64);
            int op = 0;
            while (current.ops[op].kind != OP_MUL || index-- != 0) ++op;
            owners[0] = trace.sem_tag[trace.op_s1_ssa[op]];
            owners[1] = trace.sem_tag[trace.op_s2_ssa[op]];
            if (rng.bounded(2)) std::swap(owners[0], owners[1]);
        }
''')
source = source.replace(
    '''            if (paired && sub == 0) realized = mut_semantic_block(proposed, next_trace, rng);
            else if (paired && sub == 1) realized = mut_restage(proposed, next_trace, rng);
''',
    '''            if (paired && sub < 2) {
                ++targeted_moves;
                realized = mut_restage(proposed, next_trace, rng, owners[sub]);
            }
''')
source = source.replace('        ++accepted;', '''        ++accepted;
        if (!accepted_states.insert(tier_route_signature(current)).second) ++accepted_repeats;''')
source = source.replace(
    '        // Keep only the best physically checked witness for this trajectory.',
    '''        if (pool_sizes[cost] < 16)
            std::ofstream(std::string(argv[4]) + "-pool-" + std::to_string(cost) + "-" +
                          std::to_string(pool_sizes[cost]) + ".ir") << ir;''')
source = source.replace(
    ' << " repacks=" << repacks',
    ' << " accepted_repeats=" << accepted_repeats << " targeted_moves=" << targeted_moves\n'
    '              << " repacks=" << repacks')
Path('work/paired.cpp').write_text(source)
