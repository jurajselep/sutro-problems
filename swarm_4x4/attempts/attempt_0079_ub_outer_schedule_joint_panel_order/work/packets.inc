  int mode=ri(5);
  const auto& [left,right]=panels[9+ri(3)];
  int x=left[ri(4)],y=right[ri(4)];
  int c=seed[x].cell,d=seed[y].cell;
  ops=seed;
  ops.reserve(N);
  for(int j=0;j<n;j++)pr[j]=j*64;
  int lo=left.front(), mid=right.front(), hi=right.back();
  // Only the two selected output packets cross the stage boundary.
  // Anchor the unaffected packets and preserve their internal order.
  if(mode==0 || mode==3) {
   pr[x]=64*(mid+int(ri(4)))-4;
   pr[y]=64*(mid-int(ri(4)))-8;
  } else if(mode==1){
   pr[x]=64*(y+int(ri(5))-2)+8;
   pr[y]=64*(x+int(ri(5))-2)+8;
  } else {
   if(ri(2))pr[x]=64*(lo+int(ri(mid-lo)))-4;
   if(ri(2))pr[y]=64*(mid+int(ri(hi-mid+1)))+4;
   if(pr[x]==x*64 && pr[y]==y*64)continue;
  }
  bool tree=false,route=false;
  for(int t:{x,y}){
   int cell=seed[t].cell;
   bool retree=mode!=3 && ri(3)==0;
   auto terms=prod[cell];
   for(int z:add[cell]){
    if(retree){
     int u=ri(terms.size());
     int a=terms[u];terms.erase(terms.begin()+u);
     int v=ri(terms.size());
     int b=terms[v];terms.erase(terms.begin()+v);
     ops[z].a=a+32;ops[z].b=b+32;
     terms.push_back(z);
     tree=true;
    }
    if(z>t || retree)
     pr[z]=max(pr[ops[z].a-32],pr[ops[z].b-32])+1+int(ri(3))*16;
   }
  }
  if(mode==4) {
   // Move around two completed C values using a single delayed store.
   // The retained output address is then free until that store.
   int d0=outs[ri(2)?c:d];
   int id=ops.size();
   ops.push_back({d0,-1,-1,0,-1});
   pr[id]=pr[d0-32]+64*(int(ri(20))+1);
   for(int j=0;j<16;j++)if(outs[j]==d0)output[j]=id+32;else output[j]=outs[j];
   route=true;
  } else {
   int prev=-1;
   for(int t:{x,y}){
    int r=mode==2 ? roots[t].second : roots[t].first;
    if(r==prev)continue;
    prev=r;
    auto uses=consumers[r];
    sort(uses.begin(),uses.end(),[&](auto a,auto b){return pr[a.first]<pr[b.first];});
    int mask=int(ri(15))+1;
    int first=__builtin_ctz(mask);
    auto input_at=[&](int i)->int& {
     auto [j,k]=uses[i];
     return k?ops[j].b:ops[j].a;
    };
    int v=input_at(0);
    if(mode==3 && v>=32){
     // Keep the existing staged value and replace its entire downstream
     // route with a delayed fork. The first read can go to either source.
     int source=v;
     if(ri(4)==0)source=r;
     int id=ops.size();
     ops.push_back({source,-1,-1,0,r});
     mask|=8;
     mask&=14;
     first=__builtin_ctz(mask);
     pr[id]=pr[uses[first].first]-1-int(ri(4))*48;
     for(int i=0;i<4;i++)input_at(i)=(mask&(1<<i))?id+32:v;
     route=true;
    } else {
     if(ri(3)==0)continue;
     int source=ri(2)?r:input_at(first);
     int id=ops.size();
     ops.push_back({source,-1,-1,0,r});
     pr[id]=pr[uses[first].first]-1-int(ri(3))*32;
     for(int i=0;i<4;i++)if(mask&(1<<i))input_at(i)=id+32;
     route=true;
    }
   }
  }
  if(!route&&!tree)continue;
