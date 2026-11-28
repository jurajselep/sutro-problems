"""Probe integer branches and retain exact dual cuts for infeasible children."""
import exact,sys
from exact import HighsModelStatus, floor
class Strong(exact.Proof):
    def node(self,limit):
        self.nodes+=1
        if self.nodes>limit:return None
        s=self.solver;s.run();st=s.getModelStatus()
        if st==HighsModelStatus.kInfeasible:
            _,ok,ray=s.getDualRay();assert ok
            return dict(cut=self.cut(ray))
        assert st==HighsModelStatus.kOptimal
        vals=list(s.getSolution().col_value);frac=[j for j,v in enumerate(vals) if abs(v-round(v))>1e-6]
        if not frac:return None
        def key(j):
            return (int(j in self.roles['N']),int(j in self.roles['L']),int(j in self.roles['E']),-abs(vals[j]-floor(vals[j])-0.5))
        js=sorted(frac,key=key,reverse=True)[:10]
        basis=s.getBasis();best=None
        for j in js:
            lo,hi=self.box[j];u=floor(vals[j]);sub=[];score=0;strength=0
            for a,b in ((lo,u),(u+1,hi)):
                s.changeColBounds(j,a,b);s.setBasis(basis);s.run()
                self.box[j]=[a,b]
                if s.getModelStatus()==HighsModelStatus.kInfeasible:
                    _,ok,ray=s.getDualRay();assert ok
                    sub.append(dict(cut=self.cut(ray)));score+=1
                else:
                    vv=s.getSolution().col_value
                    strength+=sum(abs(x-y)>0.15 for x,y in zip(vals,vv))
                    sub.append(None)
                self.box[j]=[lo,hi];s.changeColBounds(j,lo,hi)
            if best is None or (score,strength)>best[0]:best=((score,strength),j,u,sub)
            if score==2:break
        _,j,u,subs=best;lo,hi=self.box[j]
        for i,(a,b) in enumerate(((lo,u),(u+1,hi))):
            if subs[i] is not None:continue
            self.box[j]=[a,b];s.changeColBounds(j,a,b)
            subs[i]=self.node(limit)
            self.box[j]=[lo,hi];s.changeColBounds(j,lo,hi)
            if subs[i] is None:return None
        return dict(split=[j,u],children=subs)
if __name__=='__main__':
    exact.Proof=Strong;exact.run(int(sys.argv[1]),sys.argv[2])
