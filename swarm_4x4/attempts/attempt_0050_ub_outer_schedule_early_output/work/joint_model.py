"""CP-SAT joint suffix search with optional trees, product routing, and global coloring."""
import sys, itertools
from collections import defaultdict
from pathlib import Path
from ortools.sat.python import cp_model
from joint import ea, setup, W

class Model:
    def __init__(self, cut, seed, cap, max_copies, tiers):
        self.m=cp_model.CpModel()
        self.cut=cut
        self.tiers=tiers
        self.cap=cap
        self.pg,self.addr=ea.parse_ir_to_ssa(Path(seed).read_text())
        _,_,remaining,boundary=setup(cut,seed)
        sem=ea.decompile_semantics(self.pg)
        self.tag={v:(4*x+y if code=='A' else 16+4*x+y if code=='B' else 32+16*x+y)
                  for v,(code,x,y) in sem.items()}
        self.remaining=remaining
        self.horizon=len(self.pg.ops)+max_copies+2
        self.live=defaultdict(list)
        self.end=defaultdict(list)
        self.cost=[]
        self.values={}
        self.calendar=[]
        self.scheduled={}
        self.output=[]
        memory={self.addr[v]:v for v in range(32)}
        for op in self.pg.ops[:cut]:
            memory[self.addr[op.dest]]=op.dest
        self.available={tag:memory[a] for tag,a in boundary.items()}
        self.pre_count=defaultdict(int)
        for op in self.pg.ops[:cut]:
            for s in op.srcs:
                self.end[s].append(op.dest-31)
                self.pre_count[s]+=1
        for v in range(32+cut):
            self.val(v,max(0,v-31),True)
            self.cost.append(self.pre_count[v]*self.values[v][2])
        self.make_suffix(max_copies)
        for v,(birth,active,tier,selection) in self.values.items():
            readers=self.end[v]
            if not readers: continue
            if all(isinstance(i,int) for i in readers):
                stop=max(readers)
            else:
                stop=self.m.new_int_var(0,self.horizon+1,f'end_{v}')
                self.m.add_max_equality(stop,readers)
            if isinstance(birth,int) and isinstance(stop,int):
                if stop==birth: continue
                for t,choose in enumerate(selection,1):
                    self.live[t].append(self.m.new_optional_fixed_size_interval_var(birth,stop-birth,choose,f'vol_{v}_{t}'))
            else:
                span=self.m.new_int_var(0,self.horizon+1,f'dur_{v}')
                self.m.add(span==stop-birth).only_enforce_if(active)
                for t,choose in enumerate(selection,1):
                    self.live[t].append(self.m.new_optional_interval_var(birth,span,stop,choose,f'vol_{v}_{t}'))
        for t,intervals in self.live.items():
            self.m.add_cumulative(intervals,[1]*len(intervals),2*t-1)
        self.m.add_no_overlap(self.calendar)
        self.m.add(sum(self.cost)<=cap)
        for v in range(32+cut):
            t=ea.addr_cost(self.addr[v])
            if t<=tiers:
                self.m.add_hint(self.values[v][2],t)

    def val(self,v,birth,active):
        m=self.m
        sel=[m.new_bool_var(f'tier_{v}_{t}') for t in range(1,self.tiers+1)]
        m.add(sum(sel)==active)
        tier=m.new_int_var(0,self.tiers,f'tier_{v}')
        m.add(tier==sum(t*b for t,b in enumerate(sel,1)))
        self.values[v]=(birth,active,tier,sel)

    def sched(self,v,active):
        m=self.m
        pos=m.new_int_var(self.cut+1,self.horizon,f'pos_{v}')
        self.calendar.append(m.new_optional_fixed_size_interval_var(pos,1,active,f'exec_{v}'))
        self.val(v,pos,active)
        return pos

    def read(self,v,when,active=True):
        m=self.m
        birth,present,tier,_=self.values[v]
        m.add(birth<when).only_enforce_if(active)
        if active is True:
            self.end[v].append(when)
            self.cost.append(tier)
        else:
            m.add_implication(active,present)
            stop=m.new_int_var(0,self.horizon+1,f'use_{v}_{len(self.end[v])}')
            m.add(stop==when).only_enforce_if(active)
            m.add(stop==0).only_enforce_if(~active)
            self.end[v].append(stop)
            cost=m.new_int_var(0,self.tiers,f'cost_{v}_{len(self.end[v])}')
            m.add(cost==tier).only_enforce_if(active)
            m.add(cost==0).only_enforce_if(~active)
            self.cost.append(cost)

    def make_suffix(self,max_copies):
        m=self.m
        linear={tag:v for tag,v in self.available.items() if tag<32}
        routes={}
        copied=[]
        for tag,v in linear.items():
            made=m.new_bool_var(f'copied_{tag}')
            copied.append(made)
            rep=f'rep{tag}'
            pos=self.sched(rep,made)
            self.read(v,pos,made)
            self.scheduled[rep]=[(made,'copy',(v,))]
            routes[tag]=[]
        m.add(sum(copied)<=max_copies)
        for c in range(16):
            atoms={}
            for h in range(1,16):
                tag=32+16*c+h
                if tag in self.available:
                    atoms[h]=self.available[tag]
            for k in range(4):
                if not (self.remaining>>(4*c+k))&1: continue
                mask=1<<k
                v=f'mul{c}_{k}'
                atoms[mask]=v
                pos=self.sched(v,True)
                sources=[]
                for t in (4*(c//4)+k,16+4*k+c%4):
                    origin=linear[t]
                    rep=f'rep{t}'
                    route=m.new_bool_var(f'route_{t}_{v}')
                    routes[t].append(route)
                    self.read(rep,pos,route)
                    self.read(origin,pos,~route)
                    sources.append((route,origin,rep))
                self.scheduled[v]=[(True,'mul',sources)]
            readers=defaultdict(list)
            all_nodes=dict(atoms)
            for mask in range(1,16):
                if mask in atoms: continue
                ways=[]
                for left in all_nodes:
                    right=mask^left
                    if left<right and left&right==0 and right in all_nodes:
                        ways.append((left,right))
                if not ways: continue
                v=f'add{c}_{mask}'
                all_nodes[mask]=v
                active=True if mask==15 else m.new_bool_var(f'active_{c}_{mask}')
                pos=self.sched(v,active)
                choices=[]
                for l,r in ways:
                    used=m.new_bool_var(f'pair_{c}_{l}_{r}')
                    choices.append((used,'add',(all_nodes[l],all_nodes[r])))
                    for part in (l,r):
                        readers[part].append(used)
                        self.read(all_nodes[part],pos,used)
                m.add(sum(b for b,_,_ in choices)==active)
                self.scheduled[v]=choices
            out=all_nodes[15]
            self.output.append(out)
            self.read(out,self.horizon+1)
            for mask,v in all_nodes.items():
                if mask!=15:
                    m.add(sum(readers[mask])==self.values[v][1])
        for tag,lits in routes.items():
            rep=f'rep{tag}'
            made=self.values[rep][1]
            m.add(sum(lits)>=made)

    def run(self,timeout,label):
        s=cp_model.CpSolver()
        s.parameters.num_search_workers=4
        s.parameters.max_time_in_seconds=timeout
        print(self.m.model_stats(),flush=True)
        status=s.solve(self.m)
        print(s.response_stats(),flush=True)
        if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL): return
        prefix=self.pg.ops[:self.cut]
        existing={v:v for v in range(32+self.cut)}
        for v in sorted(self.scheduled,key=lambda v:s.value(self.values[v][0])):
            if not s.value(self.values[v][1]): continue
            _,code,src=next(opt for opt in self.scheduled[v] if s.value(opt[0]))
            if code=='mul':
                src=tuple(yes if s.value(b) else no for b,no,yes in src)
            d=len(prefix)+32
            prefix.append(ea.SSAOp(code,d,tuple(existing[a] for a in src)))
            existing[v]=d
        pg=ea.SSAProgram(prefix,tuple(existing[v] for v in self.output))
        n,b,e,r,_,_=ea.extract_liveness_and_cliques(pg)
        tier=[0]*n
        for v,i in existing.items(): tier[i]=s.value(self.values[v][2])
        ir=ea.emit_ir_from_ssa(pg,ea.color_tiers_fast(n,b,e,r,tier))
        score=ea.verify_and_score_ir(ir)
        assert score<=self.cap
        print('Canonical score:',score,flush=True)
        (W/f'{label}.ir').write_text(ir)

if __name__=='__main__':
    cut,cap,copies,tiers,seconds=map(int,sys.argv[1:])
    Model(cut,W/'base.ir',cap,copies,tiers).run(seconds,f'joint_model_{cut}_{cap}')
