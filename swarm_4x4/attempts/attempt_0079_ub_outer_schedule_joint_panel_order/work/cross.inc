  int mode=ri(5);
  const auto& [left,right]=panels[ri(panels.size())];
  int x=left[ri(2)+2],y=right[ri(3)];
  int c=seed[x].cell,d=seed[y].cell;
  if(c==d)continue;
  ops=seed;
  ops.reserve(N);
  for(int j=0;j<n;j++)pr[j]=j*32;
  int hinge=(x+y)/2;
  if(mode==0) {
   pr[x]=32*y+1;
   pr[y]=32*x-1;
  } else if(mode==1) {
   pr[x]=32*(hinge+int(ri(5))-2)+1;
   pr[y]=32*(hinge+int(ri(5))-2)-1;
  } else {
   pr[x]+=32*(int(ri(7))-2)+1;
   pr[y]+=32*(int(ri(7))-4)-1;
  }
  bool tree=false,route=false;
  for(int t:{x,y}){
   int cell=seed[t].cell;
   auto terms=prod[cell];
   bool rotate=ri(3)==0;
   for(int z:add[cell]){
    if(rotate){
     int u=ri(terms.size());
     int a=terms[u];terms.erase(terms.begin()+u);
     int v=ri(terms.size());
     int b=terms[v];terms.erase(terms.begin()+v);
     ops[z].a=a+32;ops[z].b=b+32;
     terms.push_back(z);
     tree=true;
    }
    if(rotate || abs(z-t)<=4) {
     int ready=max(pr[ops[z].a-32],pr[ops[z].b-32])+1;
     pr[z]=ready+32*int(ri(3));
    }
   }
   for(int side=0;side<2;side++){
    int& ref=side?ops[t].b:ops[t].a;
    int root=ref<32?ref:seed[ref-32].root;
    if(root<0 || ri(3)==0)continue;
    vector<int> v{root};
    for(int q:copies)if(seed[q].root==root && q+32!=ref)v.push_back(q+32);
    if((mode==4 || ri(3)==0) && v.size()>1){
     int old=ref,alt=v[ri(v.size())];
     ref=alt;
     if(alt==old)continue;
     if(alt>=32 && pr[t]<pr[alt-32] && ri(2))pr[alt-32]=pr[t]-1;
     route=true;
    } else if(ref>=32 && pr[ref-32]>=pr[t]-32){
     int old=ref;
     if(ri(3))pr[ref-32]=pr[t]-1;
     else ref=seed[ref-32].a;
     route|=old!=ref;
    }
   }
  }
  if(!route&&!tree)continue;
