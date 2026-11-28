#define main previous_search_entry
#include "search.cpp"
#undef main

int main(int argc,char**argv){
 if(argc!=3)return 2;
 auto p=parse_concrete_ir(read_text_file(argv[1]));TraceInfo tr{};if(!build_trace_info(p,tr))return 3;
 Rng rng{195669};const int n=p.n_ops,newvid=n+32;std::map<std::pair<int,uint64_t>,ConcreteProg> top;
 std::unordered_set<uint64_t> unique;int proposed=0,valid=0;
 for(int root:{1,2,20,24}){
  std::vector<int> uses;
  for(int i=0;i<n;i++)if(p.ops[i].kind==OP_MUL && (tr.sem_tag[tr.op_s1_ssa[i]]==1+root || tr.sem_tag[tr.op_s2_ssa[i]]==1+root))uses.push_back(i);
  if(uses.size()!=4)return 4;
  for(int mask=1;mask<16;mask++){
   const int first=uses[std::countr_zero(unsigned(mask))];
   for(int gap=0;gap<=first;gap++)for(int src=0;src<tr.nV;src++){
    if(tr.sem_tag[src]!=1+root || tr.birth[src]>gap)continue;
    ++proposed;std::vector<SsaNode> nodes;
    for(int i=0;i<n;i++){
     if(i==gap)nodes.push_back({OP_COPY,newvid,src,-1,1});
     const auto &o=p.ops[i];int s=tr.op_s1_ssa[i],t=tr.op_s2_ssa[i];
     for(int j=0;j<4;j++)if(uses[j]==i && (mask>>j&1)){
      if(tr.sem_tag[s]==1+root)s=newvid;else t=newvid;
     }
     nodes.push_back({o.kind,32+i,s,t,o.dst});
    }
    bool live[MAX_VALS]={};for(int o:tr.out_ssa)live[o]=true;
    for(auto it=nodes.rbegin();it!=nodes.rend();++it)if(live[it->old_vid]){live[it->s1_vid]=true;if(it->kind!=OP_COPY)live[it->s2_vid]=true;}
    std::erase_if(nodes,[&](const auto& d){return !live[d.old_vid];});
    uint64_t key=1469598103934665603ULL;for(auto &x:nodes)key=(key^(uint64_t(x.old_vid)*65536+(x.s1_vid+1)*256+x.s2_vid+1))*1099511628211ULL;
    if(!unique.insert(key).second)continue;
    ConcreteProg out{};if(!realize_ssa_with_repair(p.in_addr,nodes,tr.out_ssa,54,rng,out))continue;
    int cost=eval_and_verify_classical(out);if(cost>=INF_COST)continue;cost=ssa_tier_repack_concrete(out,cost);++valid;
    if(top.size()<24 || cost<top.rbegin()->first.first){top[{cost,key}]=out;if(top.size()>24)top.erase(std::prev(top.end()));}
   }
  }
 }
 int rank=0;for(auto &[key,out]:top){auto text=emit_concrete_ir(out);if(score_4x4_exact(text)!=key.first)return 5;
   std::ofstream(std::string(argv[2])+std::to_string(rank)+".ir")<<text;std::cout<<"record "<<rank++<<" cost "<<key.first<<"\n";}
 std::cout<<"requested "<<proposed<<" unique "<<unique.size()<<" valid "<<valid<<"\n";
}
