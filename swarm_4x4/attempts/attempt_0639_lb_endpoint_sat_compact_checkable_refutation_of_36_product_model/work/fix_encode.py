from pathlib import Path
p=Path(__file__).with_name('encode.py')
s=p.read_text();a=s.index('            data=[');b=s.index('        if lo is not None:',a)
s=s[:a]+'''            complement=limit>total//2
            if complement:limit=total-limit-1;negate=not negate
            data=[(a,-v if negate else v) for a,v in coeffs]
            level=[1]*(limit+1);remaining=0
            for weight,x in reversed(data):
                remaining+=weight
                level=[self.select(x,-1 if left<weight else level[left-weight],level[left])
                       if left<remaining else 1 for left in range(limit+1)]
            bit=-level[limit] if complement else level[limit]
            if bit!=1:self.clauses.append([] if bit==-1 else [bit])
'''+s[b:];p.write_text(s)
