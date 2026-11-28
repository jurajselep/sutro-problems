#define PLATEAU_HELPERS_ONLY
#include "plateau.cpp"

struct Origin {
    int id;
    ConcreteProg p;
};

std::vector<Origin> load(const std::string& archive, Rng& rng, size_t cap) {
    std::ifstream input(archive);
    if (!input) throw std::runtime_error("input archive unavailable");
    std::vector<Origin> result;
    std::string header, line;
    std::unordered_set<size_t> orders;
    while (std::getline(input,header)) {
        if (header.empty()) continue;
        std::istringstream fields(header);
        size_t state, vertex;
        int score;
        fields >> state >> vertex >> score;
        std::string ir;
        while (std::getline(input,line) && line!="END") ir+=line+'\n';
        if (line!="END") break;
        if (score!=665 || !orders.insert(vertex).second) continue;
        size_t slot = result.size() < cap ? result.size() : rng.bounded(orders.size());
        if (slot==0 && !result.empty()) continue; // keep the root for the direct control
        if (slot>=cap) continue;
        Origin o{int(state),parse_concrete_ir(ir)};
        if (slot==result.size()) result.push_back(o);
        else result[slot]=o;
    }
    return result;
}

int main(int argc,char** argv) {
    if (argc!=5) return 2;
    const std::string prefix=argv[2];
    auto start=std::chrono::steady_clock::now();
    auto elapsed=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    double seconds=std::stod(argv[3]);
    Rng rng(std::stoull(argv[4]));
    auto origins=load(argv[1],rng,1800);
    std::ofstream near(prefix+".near");
    std::unordered_set<std::string> fingerprints;
    int best=665, expanded=0, saved=0;
    long proposals=0, legal=0, tie=0;
    for (const auto& origin:origins) {
        if (elapsed()>seconds || best<665) break;
        auto& p=origin.p;
        TraceInfo t;
        if (!build_trace_info(p,t)) return 3;
        int n=p.n_ops;
        Order identity{};
        std::iota(identity.begin(),identity.end(),0);
        int local=0;
        auto evaluate=[&](const Order& order,int i,int j,int method) {
            for (int preserve_slots : {0,1}) {
                ++proposals;
                ConcreteProg q;
                if (!replay(p,t,order,preserve_slots,q)) continue;
                ++legal;
                int score=eval_and_verify_classical(q);
                if (score==665) ++tie;
                if (score <= 666 && score >= 665 && saved<1400 && local<6 && score==666) {
                    TraceInfo next;
                    if (!build_trace_info(q,next)) return;
                    auto shape=arithmetic_key(q,next)+fanout_key(q,next);
                    if (fingerprints.insert(shape).second) {
                        near << origin.id << '\t' << score << "\tfrontier\t" << method << '\t'
                             << i << '\t' << j << '\t' << preserve_slots << '\n'
                             << emit_concrete_ir(q) << "\nEND\n";
                        ++local;
                        ++saved;
                    }
                }
                if (score<best) {
                    best=score;
                    std::ofstream(prefix+".best.ir") << emit_concrete_ir(q) << '\n';
                    std::ofstream(prefix+".exit.tsv") << origin.id << '\t' << score
                        << '\t' << method << '\t' << i << '\t' << j << '\t' << preserve_slots << '\n';
                    std::cout<<"EXIT "<<origin.id<<" "<<method<<" "<<i<<" "<<j<<" "<<preserve_slots
                        <<" score="<<score<<std::endl;
                }
            }
        };
        for (int i=0;i<n && best>=665;++i) for (int j=0;j<n && best>=665;++j) {
            if (i==j) continue;
            Order order=identity;
            relocate(order,i,j);
            evaluate(order,i,j,0);
            if (j>i+1) {
                order=identity;
                std::swap(order[i],order[j]);
                evaluate(order,i,j,1);
            }
        }
        ++expanded;
        if (expanded==1 || expanded%100==0)
            std::cout<<"FRONTIER seconds="<<elapsed()<<" parents="<<expanded<<" proposals="<<proposals
                <<" legal="<<legal<<" tied="<<tie<<" emitted="<<saved<<" best="<<best<<std::endl;
        near.flush();
    }
    std::cout<<"DONE seconds="<<elapsed()<<" parents="<<expanded<<" proposals="<<proposals
        <<" legal="<<legal<<" tied="<<tie<<" emitted="<<saved<<" best="<<best<<std::endl;
}
