"""Find split/Farkas witnesses for integer infeasibility under the strict tier bounds."""
import lp
from lp import c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,d,dd,g
from itertools import product
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog

H=dd
base=lp.base.copy()
for n in ('hinc','hfour','hnine','hcomb4','hcomb9','hhall4r','hhall9r'):
    del base[n]
base['hcap']=387-t0-n1-p-q1-n4-m4-q4-e4-r9
base.update(hI=H-120-c-g,
    hf4=4+m4+n1+d+2*p-H,hf9=r9+c+n1+d+2*p-22-H,
    hm4=n0+m4+36+2*d+4*p-2*H,hm9=n0+r9+c+10+2*d+4*p-2*H,
    hl4=c+2*(4+m4+n0+d)+4*p-32-2*H,hl9=c+2*(r9+c+n0+d)+4*p-76-2*H)
base.update(hcopyR4=c+t0+n0+2*m4+2*p-88-2*H,hcopyR9=3*c+t0+n0+2*r9+2*p-140-2*H,
            hcheapR4=t0+m4+2*p-28-2*H,hcheapR9=t0+r9+c+2*p-54-2*H)
groups=[lp.qoptions,
        [{'hp0':p-40},{'hp1':H-121}],
        [{'hca':base['hcheapR4']-1},{'hcb':n0+m4+36+4*p-2*H}],
        [{'hcc':base['hcheapR9']-1},{'hcd':n0+r9+c+10+4*p-2*H}],
        [{'outside':4*p-152-3*c-g,'large':p-39},{'surplus':4*H-485-5*c}]]

D=lp.vertices
base.update(hphys=D+2*p-H,hv4=4+m4+n1+d-D,hv9=r9+c+n1+d-22-D,
            hvc4=n0+m4+36+2*d-2*D,hvc9=n0+r9+c+10+2*d-2*D)
families=[(35, 0, 52), (36, 0, 50), (36, 0, 51), (36, 1, 51), (36, 1, 52), (36, 2, 52), (37, 0, 48), (37, 1, 49), (37, 2, 50), (37, 3, 51), (38, 0, 46), (38, 1, 47), (38, 2, 48), (38, 3, 49), (39, 0, 43), (39, 1, 44), (40, 2, 43), (40, 2, 44)]
family_vars=[7,0,14]
