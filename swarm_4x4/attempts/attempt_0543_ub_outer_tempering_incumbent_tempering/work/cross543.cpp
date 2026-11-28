// Search paired adjoint capture seams using the existing checked physical replay.
#define main prior_attempt_main
#include "../../attempt_0416_ub_outer_tempering_incumbent_tempering/work/cycle.cpp"
#undef main

using Nodes = std::vector<SsaNode>;

bool restage_incidence(ConcreteProg& p, const TraceInfo& ti, Rng& rng) {
    // Pick an incident A and B pair by sampling their common product.
    int pivot = rng.bounded(p.n_ops);
    if (p.ops[pivot].kind != OP_MUL) return false;
    int a = ti.sem_tag[ti.op_s1_ssa[pivot]]-1;
    int b = ti.sem_tag[ti.op_s2_ssa[pivot]]-1;
    if (a >= 16) std::swap(a,b);
    if (a < 0 || b < 16 || a >= 16 || b >= 32) return false;
    Nodes nodes;
    std::array<std::vector<int>,2> old_stages;
    const std::array<int,2> owners = {a,b};
    for (int i=0; i<p.n_ops; ++i) {
        const auto& op = p.ops[i];
        int v = 32+i;
        int src1 = ti.op_s1_ssa[i];
        int src2 = ti.op_s2_ssa[i];
        int owner = ti.sem_tag[src1]-1;
        if (op.kind == OP_COPY && (owner==a || owner==b)) {
            old_stages[owner==b].push_back(v);
            continue;
        }
        if (op.kind == OP_MUL) {
            if (ti.sem_tag[src1] == a+1 || ti.sem_tag[src1] == b+1)
                src1 = ti.sem_tag[src1]-1;
            if (ti.sem_tag[src2] == a+1 || ti.sem_tag[src2] == b+1)
                src2 = ti.sem_tag[src2]-1;
        }
        nodes.push_back({op.kind,v,src1,src2,op.dst});
    }

    // Exchange priorities across the shared product and repair by dependencies.
    if (rng.bounded(3)) {
        int hub = -1;
        for (int i=0; i<(int)nodes.size(); ++i)
            if (nodes[i].old_vid==32+pivot) { hub=i; break; }
        if (hub < 0) return false;
        int lo = std::max(0,hub-rng.range(2,9));
        int hi = std::min((int)nodes.size(),hub+rng.range(3,10));
        auto priority = std::vector<SsaNode>(nodes.begin()+lo,nodes.begin()+hi);
        std::rotate(priority.begin(),priority.begin()+rng.bounded(priority.size()),priority.end());
        std::unordered_set<int> pending;
        for (auto node:priority) pending.insert(node.old_vid);
        for (int i=lo; i<hi; ++i) {
            auto it = std::find_if(priority.begin(),priority.end(),[&](auto n) {
                return !pending.count(n.s1_vid) &&
                    (n.kind==OP_COPY || !pending.count(n.s2_vid));
            });
            if (it==priority.end()) return false;
            nodes[i]=*it;
            pending.erase(it->old_vid);
            priority.erase(it);
        }
    }

    int next_id = 32 + p.n_ops;
    std::vector<std::pair<int,SsaNode>> insertions;
    for (int which=0; which<2; ++which) {
        int owner = owners[which];
        std::vector<int> readers;
        for (int i=0; i<(int)nodes.size(); ++i)
            if (nodes[i].kind==OP_MUL && (nodes[i].s1_vid==owner || nodes[i].s2_vid==owner))
                readers.push_back(i);
        if (readers.size()!=4) return false;
        int shared = 0;
        for (int j=0; j<4; ++j) if (nodes[readers[j]].old_vid==32+pivot) shared=j;
        int mask = rng.bounded(5) ? 15 : rng.range(1,15) | (1<<shared);
        int cut = (1<<shared)-1;
        int prefix_mask = rng.bounded(3)==0 ? (mask & cut) : mask;
        if (rng.bounded(5)==0) prefix_mask = mask & rng.range(1,14);
        if (!prefix_mask) prefix_mask = mask;
        int suffix_mask = mask ^ prefix_mask;
        if (suffix_mask && std::countr_zero((unsigned)suffix_mask) < std::countr_zero((unsigned)prefix_mask))
            std::swap(prefix_mask,suffix_mask);
        int old_addr = old_stages[which].empty() ? 2+which : ti.phys_addr[old_stages[which].front()];
        int first = readers[std::countr_zero((unsigned)prefix_mask)];
        int first_slot = std::max(0,first-rng.range(0,4));
        int uid = next_id++;
        insertions.emplace_back(first_slot,SsaNode{OP_COPY,uid,owner,-1,(uint8_t)old_addr});
        int second_id = -1;
        if (suffix_mask) {
            int second = readers[std::countr_zero((unsigned)suffix_mask)];
            int second_slot = std::max(first_slot,second-rng.range(0,3));
            second_id = next_id++;
            int parent = rng.bounded(4) ? uid : owner;
            int addr = rng.bounded(3) ? old_addr : rng.range(1,4);
            insertions.emplace_back(second_slot,SsaNode{OP_COPY,second_id,parent,-1,(uint8_t)addr});
        }
        for (int j=0; j<4; ++j) {
            int endpoint = (prefix_mask & (1<<j)) ? uid : (suffix_mask & (1<<j)) ? second_id : owner;
            auto& n = nodes[readers[j]];
            if (n.s1_vid==owner) n.s1_vid = endpoint;
            else n.s2_vid = endpoint;
        }
    }
    std::stable_sort(insertions.begin(),insertions.end(),[](auto& x,auto& y){return x.first<y.first;});
    for (int i=0; i<(int)insertions.size(); ++i)
        nodes.insert(nodes.begin()+insertions[i].first+i,insertions[i].second);
    ConcreteProg result{};
    if (!realize_ssa_with_repair(p.in_addr,nodes,ti.out_ssa,44,rng,result)) return false;
    p = result;
    return true;
}

int main(int argc,char** argv) {
    if (argc!=6) return 2;
    auto initial = parse_concrete_ir(read_text_file(argv[1]));
    auto control = parse_concrete_ir(read_text_file(argv[2]));
    TraceInfo original;
    if (!build_trace_info(control,original)) return 3;
    auto baseline = adjoint_signatures(control,original);
    Rng rng(std::stoull(argv[3]));
    double seconds = std::stod(argv[4]);
    auto start = std::chrono::steady_clock::now();
    auto elapsed = [&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    auto current = initial, best = initial;
    TraceInfo trace;
    if (!build_trace_info(current,trace)) return 4;
    int cost = eval_and_verify_classical(current);
    int best_cost = cost;
    int distinct_cost = 100000;
    uint64_t valid=0, seam=0, seam_valid=0, accepted=0;
    std::unordered_set<uint64_t> seen;
    for (uint64_t step=0; ; ++step) {
        if ((step & 1023)==0 && elapsed()>=seconds) break;
        int phase = step % 120000;
        if (!phase) {
            current=best;
            cost=best_cost;
            if (!build_trace_info(current,trace)) return 5;
        }
        auto proposal = current;
        bool try_seam = rng.bounded(100)<28;
        seam += try_seam;
        if (try_seam) {
            if (!restage_incidence(proposal,trace,rng)) continue;
        } else {
            int move=rng.bounded(100);
            bool ok = move<20 ? mut_recolor_def(proposal,trace,rng,44)
                : move<40 ? mut_kempe_ssa(proposal,trace,rng,44)
                : move<62 ? mut_topo_shift(proposal,trace,rng,44)
                : move<74 ? mut_rotate_add_tree(proposal,trace,rng,44)
                : move<88 ? mut_restage(proposal,trace,rng)
                : mut_capture_cycle(proposal,trace,rng);
            if (!ok) continue;
        }
        int score=eval_and_verify_classical(proposal);
        if (score>=INF_COST) continue;
        ++valid;
        seam_valid += try_seam;
        if (try_seam && score<=cost+12) {
            reroute_to_cheapest_replicas(proposal);
            score=eval_and_verify_classical(proposal);
            score=ssa_tier_repack_concrete(proposal,score);
        }
        double temperature=phase < 20000 ? 0.0 : 0.65*(120000-phase)/100000;
        if (score>cost && (temperature==0 || rng.uniform01()>=std::exp((cost-score)/temperature))) continue;
        current=proposal;
        cost=score;
        ++accepted;
        if (!build_trace_info(current,trace)) return 6;
        if (cost<=best_cost) {
            best=current;
            best_cost=cost;
        }
        if (cost>std::min(distinct_cost,667)) continue;
        auto sig=structural_signature(current,trace);
        if (seen.count(sig)) continue;
        seen.insert(sig);
        auto shape=adjoint_signatures(current,trace);
        if (shape.first==baseline.first || shape.second==baseline.second) continue;
        auto ir=emit_concrete_ir(current);
        if (score_4x4_exact(ir)!=cost) return 7;
        if (cost<distinct_cost) {
            distinct_cost=cost;
            std::ofstream(std::string(argv[5])+".ir")<<ir;
            std::cout<<"witness "<<cost<<" elapsed "<<elapsed()<<" seam "<<try_seam<<std::endl;
        }
        if (seen.size()<90)
            std::ofstream(std::string(argv[5])+".pool",std::ios::app)<<cost<<'\n'<<ir<<"END\n";
    }
    std::cout<<"valid "<<valid<<" seam "<<seam_valid<<'/'<<seam
             <<" accepted "<<accepted<<" best "<<best_cost<<" distinct "<<distinct_cost<<std::endl;
}
