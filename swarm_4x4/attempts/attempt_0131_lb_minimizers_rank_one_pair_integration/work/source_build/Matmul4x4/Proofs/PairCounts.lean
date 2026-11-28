import Matmul4x4.Proofs.PairBranch0
import Matmul4x4.Proofs.PairBranch1
import Matmul4x4.Proofs.PairBranch2
import Matmul4x4.Proofs.PairBranch3

namespace Matmul4x4.Proofs.PairIntegration

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
private theorem refute (c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g : Int)
    (hc1 : 0 ≤ c+n1-31)
    (hc4 : 0 ≤ c+n4-28)
    (hpaired : 0 ≤ -5*c+4*n1+4*m4+6*p+4*q1-528)
    (he : 0 ≤ e4-12)
    (hspill : 0 ≤ q4+e4-13)
    (hcopy9 : 0 ≤ c+2*n0+2*t0+4*p+4*r9-760)
    (hreserve0 : 0 ≤ -n0+t0-3*p-d-32)
    (hreserve1 : 0 ≤ -p+2*q1-2*d-32)
    (hdual : 0 ≤ -10*c+4*n0+4*m4+16*p+8*d-816)
    (hpair9 : 0 ≤ -c+4*n1+8*p+4*r9+4*d-568)
    (hhall9 : 0 ≤ 2*c+2*n0+4*p+2*r9+2*d-316)
    (hcap : 0 ≤ -n1-n4-m4-q4-t0-p-q1-e4-r9+382)
    (hinc : 0 ≤ -5*c+8*p+4*dd-480)
    (hfour : 0 ≤ n1+m4+d-dd+4)
    (hnine : 0 ≤ c+n1+r9+d-dd-22)
    (hcomb9 : 0 ≤ c+n0+r9+2*d-2*dd+10)
    (hhall9r : 0 ≤ c+2*n0+4*p+2*r9+2*d-2*g-316)
    (hgl : 0 ≤ -c+4*g)
    (zc : 0 ≤ c)
    (zd : 0 ≤ d)
    (finals : (0 ≤ -q4 ∧ 0 ≤ q4 ∧ 0 ≤ 3*n4+m4-96 ∧ 0 ≤ n4+m4-43) ∨ (0 ≤ -q4+1 ∧ 0 ≤ q4-1 ∧ 0 ≤ 3*n4+m4-95 ∧ 0 ≤ n4+m4-42) ∨ (0 ≤ -q4+2 ∧ 0 ≤ q4-2 ∧ 0 ≤ 3*n4+m4-92 ∧ 0 ≤ n4+m4-39) ∨ (0 ≤ q4-3))
    (left : 0 ≤ -5*c+2*m4+2*t0+4*p-538 ∨ 0 ≤ -5*c+2*n0+2*m4+8*p-408)
    (right : 0 ≤ -3*c+2*t0+4*p+2*r9-590 ∨ 0 ≤ -3*c+2*t0+2*p+2*r9-524)
    (bad : (0 ≤ -p+34) ∨ (0 ≤ p-37) ∨ (0 ≤ -p+35 ∧ 0 ≤ -dd+49 ∧ 0 ≤ p-35) ∨ (0 ≤ -p+35 ∧ 0 ≤ dd-51 ∧ 0 ≤ p-35) ∨ (0 ≤ p-36 ∧ 0 ≤ -dd+47 ∧ 0 ≤ -p+36) ∨ (0 ≤ p-36 ∧ 0 ≤ dd-49 ∧ 0 ≤ -p+36)) : False := by
  rcases finals with ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | hqa
  all_goals rcases left with hch | hch
  all_goals rcases right with hch9 | hch9
  all_goals rcases bad with hpbad | hpbad | ⟨hpbad,hdbad,hpexact⟩ | ⟨hpbad,hdbad,hpexact⟩ | ⟨hpbad,hdbad,hpexact⟩ | ⟨hpbad,hdbad,hpexact⟩
  · exact Numeric.branch_0000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hcap zc hch9 hpbad
  · exact Numeric.branch_0001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hhall9r hgl zd hqfinal hpbad
  · exact Numeric.branch_0002 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_0003 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hqfinal hdbad hpexact
  · exact Numeric.branch_0004 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hhall9 hcap hinc zd hqfinal hdbad hpexact
  · exact Numeric.branch_0005 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hqfinal hpbad hdbad
  · exact Numeric.branch_0010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hcap zc hch9 hpbad
  · exact Numeric.branch_0011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hhall9r hgl zd hqfinal hch9 hpbad
  · exact Numeric.branch_0012 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_0013 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hcap hfour hcomb9 hqfinal hch9 hdbad hpexact
  · exact Numeric.branch_0014 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hhall9 hcap hinc zd hqfinal hdbad hpexact
  · exact Numeric.branch_0015 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hcomb9 zd hqfinal hch9 hpbad hdbad
  · exact Numeric.branch_0100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hspill hreserve0 hreserve1 hdual hpair9 hcap zc hch hpbad
  · exact Numeric.branch_0101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hhall9r hgl zd hqfinal hpbad
  · exact Numeric.branch_0102 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_0103 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hreserve0 hreserve1 hpair9 hcap hnine hcomb9 hch hdbad hpexact
  · exact Numeric.branch_0104 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hhall9 hcap hinc zd hqfinal hdbad hpexact
  · exact Numeric.branch_0105 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hqfinal hpbad hdbad
  · exact Numeric.branch_0110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hcap zc hch9 hpbad
  · exact Numeric.branch_0111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hhall9r hgl zd hqfinal hch9 hpbad
  · exact Numeric.branch_0112 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_0113 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hspill hreserve0 hreserve1 hcap hfour hnine hcomb9 hch hch9 hdbad hpexact
  · exact Numeric.branch_0114 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hhall9 hcap hinc zd hqfinal hdbad hpexact
  · exact Numeric.branch_0115 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hcomb9 zd hqfinal hch9 hpbad hdbad
  · exact Numeric.branch_1000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hcap zc hch9 hpbad
  · exact Numeric.branch_1001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hhall9r hgl zd hqfinal hpbad
  · exact Numeric.branch_1002 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_1003 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hcap hcomb9 hqfinal hch9 hpbad hdbad hpexact
  · exact Numeric.branch_1004 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_1005 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hqfinal hpbad hdbad
  · exact Numeric.branch_1010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hcap zc hch9 hpbad
  · exact Numeric.branch_1011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hhall9r hgl zd hqfinal hch9 hpbad
  · exact Numeric.branch_1012 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_1013 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hspill hreserve1 hcap hfour zc hch9 hdbad hpexact
  · exact Numeric.branch_1014 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_1015 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hcap hcomb9 hqfinal hch9 hpbad hdbad
  · exact Numeric.branch_1100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hspill hreserve0 hreserve1 hdual hpair9 hcap zc hch hpbad
  · exact Numeric.branch_1101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hinc hcomb9 hhall9r hgl zd hqfinal hpbad
  · exact Numeric.branch_1102 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_1103 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hreserve0 hreserve1 hpair9 hcap hnine hcomb9 hch hdbad hpexact
  · exact Numeric.branch_1104 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_1105 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hspill hreserve0 hreserve1 hdual hpair9 hcap hcomb9 hqfinal hch hpbad hdbad
  · exact Numeric.branch_1110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired hspill hcap zc hch9 hpbad
  · exact Numeric.branch_1111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hspill hreserve0 hreserve1 hcap hhall9r hgl zd hqfinal hch9 hpbad
  · exact Numeric.branch_1112 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_1113 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hspill hreserve0 hreserve1 hcap hfour hnine hcomb9 hch hch9 hdbad hpexact
  · exact Numeric.branch_1114 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_1115 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc1 hc4 hpaired hspill hreserve0 hreserve1 hcap hcomb9 hqfinal hch9 hpbad hdbad
  · exact Numeric.branch_2000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqb hch9 hpbad
  · exact Numeric.branch_2001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqb hpbad
  · exact Numeric.branch_2002 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_2003 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hcopy9 hreserve0 hreserve1 hcap hfour hcomb9 hqb hch9 hdbad hpexact
  · exact Numeric.branch_2004 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_2005 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hcap hinc hfour hhall9r hgl hqb hch9 hpbad hdbad hpexact
  · exact Numeric.branch_2010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqb hch9 hpbad
  · exact Numeric.branch_2011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqb hpbad
  · exact Numeric.branch_2012 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_2013 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve1 hcap hfour zc hqb hch9 hdbad hpexact
  · exact Numeric.branch_2014 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_2015 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve1 hcap hfour zc hqb hch9 hpbad hdbad
  · exact Numeric.branch_2100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hdual hpair9 hcap zc hqb hch hpbad
  · exact Numeric.branch_2101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqb hpbad
  · exact Numeric.branch_2102 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_2103 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hpair9 hcap hnine hcomb9 hqb hch hdbad hpexact
  · exact Numeric.branch_2104 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_2105 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hpair9 hcap hnine hcomb9 hqb hch hpbad hdbad
  · exact Numeric.branch_2110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqb hch9 hpbad
  · exact Numeric.branch_2111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqb hpbad
  · exact Numeric.branch_2112 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_2113 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap hfour hnine hcomb9 hqb hch hch9 hdbad hpexact
  · exact Numeric.branch_2114 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_2115 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap hfour hnine hcomb9 hqb hch hch9 hpbad hdbad
  · exact Numeric.branch_3000 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqa hch9 hpbad
  · exact Numeric.branch_3001 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqa hpbad
  · exact Numeric.branch_3002 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hpbad hdbad
  · exact Numeric.branch_3003 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hcopy9 hreserve0 hreserve1 hcap hfour hnine hcomb9 zc hqa hch hdbad
  · exact Numeric.branch_3004 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_3005 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqa hpbad
  · exact Numeric.branch_3010 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqa hch9 hpbad
  · exact Numeric.branch_3011 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqa hpbad
  · exact Numeric.branch_3012 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqa hch9 hpbad
  · exact Numeric.branch_3013 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve1 hcap hfour zc hqa hch9 hdbad
  · exact Numeric.branch_3014 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_3015 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve1 hcap hfour zc hqa hch9 hpbad hdbad
  · exact Numeric.branch_3100 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hdual hpair9 hcap zc hqa hch hpbad
  · exact Numeric.branch_3101 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqa hpbad
  · exact Numeric.branch_3102 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hdual hpair9 hcap zc hqa hch hpbad
  · exact Numeric.branch_3103 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hpair9 hcap hcomb9 zc hqa hch hdbad hpexact
  · exact Numeric.branch_3104 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_3105 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hreserve1 hpair9 hcap hnine hcomb9 hqa hch hpbad hdbad
  · exact Numeric.branch_3110 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqa hch9 hpbad
  · exact Numeric.branch_3111 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve0 hcap hhall9r hgl hqa hpbad
  · exact Numeric.branch_3112 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hcap zc hqa hch9 hpbad
  · exact Numeric.branch_3113 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 hpaired he hreserve1 hcap hfour zc hqa hch9 hdbad
  · exact Numeric.branch_3114 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hinc zc hdbad hpexact
  · exact Numeric.branch_3115 c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g hc4 he hreserve0 hreserve1 hcap hfour hnine hcomb9 hqa hch hch9 hpbad hdbad

theorem pair_counts (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d distinct : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 760 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 590 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      524 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 568 + c ≤ 4*(r₉+n₁+d)+8*prod)
    (hhall : 264 ≤ 2*(m₄+n₀+d)+4*prod)
    (hhall₉ : 316 ≤ 2*(r₉+c+n₀+d)+4*prod)
    (htwo : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)


    (hcap : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 382)
    (hinc : 480 + 5*c ≤ 4*distinct + 8*prod)
    (hfour : distinct ≤ 4 + m₄ + n₁ + d)
    (hnine : distinct + 22 ≤ r₉ + c + n₁ + d)
    (hcomb4 : 2*distinct ≤ n₀ + m₄ + 36 + 2*d)
    (hcomb9 : 2*distinct ≤ n₀ + r₉ + c + 10 + 2*d)
    (hhall4r : 32 + 2*(120+c+(c+3)/4) ≤ c+2*(4+m₄+n₀+d)+4*prod)
    (hhall9r : 76 + 2*(120+c+(c+3)/4) ≤ c+2*(r₉+c+n₀+d)+4*prod) :
    (prod = 35 ∧ distinct = 50) ∨ (prod = 36 ∧ distinct = 48) := by
  apply Classical.byContradiction
  intro hbad
  apply refute (c : Int) (n₀ : Int) (n₁ : Int) (n₄ : Int) (m₄ : Int) (q₄ : Int) (t₀ : Int) (prod : Int) (q₁ : Int) (e₄ : Int) (r₉ : Int) (d : Int) (distinct : Int) (((c+3)/4 : Nat) : Int)
  · clear hc₀ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    omega -splitDisjunctions
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    by_cases hq : q₄ ≤ 2
    · have hv := hoverlap hq
      have hf := htwo hq
      have hcases : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · apply Or.inl
        simp only [TwoFinalCuts.loss, reduceIte] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    rcases hcharge with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r hbad
    rcases hcharge₉ with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · clear hc₀ hc₁ hc₄ ht hproduct hcheap hq₁ hcharge hpaired hcut3 he hspill hoverlap hmix hr₉ hcopy₄ hcopy₉ hcharge₉ hreserve₀ hreserve₁ hdual hpair₉ hhall hhall₉ htwo hcap hinc hfour hnine hcomb4 hcomb9 hhall4r hhall9r
    omega

end Matmul4x4.Proofs.PairIntegration
