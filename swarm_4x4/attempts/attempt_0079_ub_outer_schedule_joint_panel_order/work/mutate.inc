  int mode=ri(5);
  const auto& [left,right]=panels[ri(panels.size())];
  int x=left[ri(left.size())],y=right[ri(right.size())];
  int c=seed[x].cell,d=seed[y].cell;
  ops=seed;
  ops.reserve(N);
  for(int j=0;j<n;j++)pr[j]=j*64;
  // Move the two product packets at the stage boundary, with optional
  // whole-stage transposition and delayed interleaving.
  int boundary=right.front();
  if(mode==0 || mode==3){
   pr[x]=64*(boundary+int(ri(5)))-3;
   pr[y]=64*(boundary-int(ri(4)))-5;
  } else if(mode==1 || mode==4){
   int width=right.front()-left.front();
   int step=right.back()-right.front()+1;
   for(int j:left)pr[j]+=64*step;
   for(int j:right)pr[j]-=64*width;
   pr[x]+=int(ri(193))-96;
   pr[y]+=int(ri(193))-96;
  } else {
   swap(pr[x],pr[y]);
   pr[x]+=int(ri(193))-96;
   pr[y]+=int(ri(193))-96;
  }
  for(const auto* stage:{&left,&right}){
   int r=roots[stage->front()].second;
   int minpr=1<<29, first=-1;
   for(int i:*stage)if(pr[i]<minpr){minpr=pr[i];first=i;}
   for(int v:{seed[first].a,seed[first].b})if(v>=32 && seed[v-32].root==r)
    pr[v-32]=minpr-1;
  }
  bool tree=false,route=false;
  for(int cell:{c,d}){
   if(mode==3) continue;
   auto terms=prod[cell];
   const bool retree=mode==4 || ri(3)!=0;
   for(int j=0;j<3;j++){
    int z=add[cell][j];
    if(!retree){
     pr[z]=max({pr[ops[z].a-32]+1,pr[ops[z].b-32]+1,pr[z]+int(ri(257))-128});
     continue;
    }
    int u=ri(terms.size());
    int a=terms[u];terms.erase(terms.begin()+u);
    int v=ri(terms.size());
    int b=terms[v];terms.erase(terms.begin()+v);
    tree|=(min(a,b)+32!=min(ops[z].a,ops[z].b)||max(a,b)+32!=max(ops[z].a,ops[z].b));
    ops[z].a=a+32;ops[z].b=b+32;
    int ready=max(pr[a],pr[b])+1;
    pr[z]=ri(2)?ready+int(ri(4))*32:max(ready,pr[z]+int(ri(129))-64);
    terms.push_back(z);
   }
  }
  for(int t:{x,y}){
   int r=ri(3)?roots[t].first:roots[t].second;
   if(mode==4)r=roots[t].second;
   vector<pair<int,int>> uses=consumers[r];
   sort(uses.begin(),uses.end(),[&](auto a,auto b){return pr[a.first]<pr[b.first];});
   if(uses.size()!=4)continue;
   if(ri(4)==0)continue;
   int early=ri(3), mask=0;
   for(int u=early+1;u<4;u++)if(ri(4))mask|=1<<u;
   if(!mask)continue;
   int first=__builtin_ctz(mask), h=uses[first].first;
   int source=ops[uses[early].first].a;
   if(uses[early].second)source=ops[uses[early].first].b;
   if(ri(4)==0)source=r;
   int id=ops.size();
   ops.push_back({source,-1,-1,0,r});
   pr[id]=pr[h]-1-int(ri(3))*32;
   for(int u=0;u<4;u++)if(mask&(1<<u)){
    auto [i,j]=uses[u];
    (j?ops[i].b:ops[i].a)=id+32;
   }
   route=true;
  }
  if(!route&&!tree)continue;
