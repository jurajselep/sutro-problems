from itertools import combinations
from math import comb
from pathlib import Path
work=Path(__file__).resolve().parent
proof=work.parent/'candidate/lean/Matmul4x4/Proofs'
vis=[sum(1<<s for s in range(1,16) if (s&t).bit_count()%2) for t in range(16)]
inv=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
dual=[sum(1<<s for s in range(1,16) if (inv[s]&h).bit_count()%2) for h in range(16)]
def mul(a,b):
    z=0
    for _ in range(4):
        if b&1:z^=a
        b>>=1
        a=(a<<1)^(19 if a&8 else 0)
    return z
def arr(v):return '['+','.join(map(str,v))+']'
rows=[]
for ex in sorted(combinations(range(1,16),4), key=lambda e: sum(comb(x-1,i+1) for i,x in enumerate(e))):
    mask=sum(1<<s for s in ex); ordinary=65534^mask; union=0
    for t in range(1,16):
        if any(vis[t]&ordinary&~d==0 for d in dual):union|=vis[t]
    missing=[s for s in range(1,16) if not union>>s&1]
    if missing: rows.append(f'⟨{mask},{missing[0]},[],[]⟩')
    else:
        scale=next(i for i in range(1,16) if {mul(i,s) for s in [1,8,10,12]}==set(ex))
        po=[mul(scale,s) for s in [5,14,15,15,15,15,15]]
        ne=[mul(scale,s) for s in [2,4,4,11,11,11,13]]
        rows.append(f'⟨{mask},0,{arr(po)},{arr(ne)}⟩')
prefix='namespace Matmul4x4.Proofs.FourMaskData\nopen FourMaskSound FourMaskCheck\n'
suite=[]
for i,start in enumerate(range(0,len(rows),64)):
    lane=f'FourMaskPage{i:02}'
    suite.append(lane)
    content='import Matmul4x4.Proofs.FourMaskCheck\n'+prefix
    content+=f'def page{i} : Array Cert := #[\n'+',\n'.join(rows[start:start+64])+']\n'
    content+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem ok{i} : page{i}.toList.all check=true := by decide +kernel\n'
    (proof/f'{lane}.lean').write_text(content+'end Matmul4x4.Proofs.FourMaskData\n')
(work/'pages').write_text('\n'.join(suite)+'\n')
con=''.join('import Matmul4x4.Proofs.'+n+'\n' for n in suite)+prefix
con+='def fallback : Cert := ⟨30,8,[],[]⟩\ntheorem fallback_ok : check fallback=true := by decide +kernel\n'
con+='def get (a : Array Cert) (n : Nat) : Cert := a[n]?.getD fallback\n'
con+='theorem get_ok (a : Array Cert) (all : a.toList.all check=true) (n : Nat) : check (get a n)=true := by\n  unfold get\n  cases h : a[n]? with\n  | none => exact fallback_ok\n  | some c =>\n    apply List.all_eq_true.mp all c\n    exact Array.mem_def.mp (Array.mem_of_getElem? h)\n'
con+='def choose (n : Nat) : Cert := match n/64 with\n'
for i in range(len(suite)):con+=f'  | {i} => get page{i} (n%64)\n'
con+='  | _ => fallback\ntheorem choose_ok (n : Nat) : check (choose n)=true := by\n  unfold choose\n  split\n'
for i in range(len(suite)):con+=f'  · exact get_ok _ ok{i} _\n'
con+='  · exact fallback_ok\n'
con+='def coeff (x : F) (k : Nat) : Nat := (#[\n'+',\n'.join('#'+arr([comb(max(n-1,0),j) for j in range(5)]) for n in range(16))+'] : Array (Array Nat))[x.val]?.getD #[] |>.getD k 0\n'
con+='def rankPart (x y z w : F) := coeff x (1+(decide (y<x)).toNat+(decide (z<x)).toNat+(decide (w<x)).toNat)\n'
con+='def atFour (i j k l : F) := choose (rankPart i j k l+rankPart j i k l+rankPart k i j l+rankPart l i j k)\n'
con+='def key (i j k l : F) := 2^i.val ||| 2^j.val ||| 2^k.val ||| 2^l.val\n'
con+='end Matmul4x4.Proofs.FourMaskData\n'
(proof/'FourMaskData.lean').write_text(con)
