from basis import *
rows=options(0,0)[1]
partner={}
for a,b,_ in rows:
    assert a not in partner and b not in partner
    partner[a]=b;partner[b]=a
assert len(partner)==30
def key(a):return 16*a[0]+a[1]
table=[256]*256
for a,b in partner.items():table[key(a)]=key(b)
src="""import Matmul4x4.Proofs.SaturatedIncidence
import Matmul4x4.Proofs.FourMaskWords

namespace Matmul4x4.Proofs.ClosedPairClass
open Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf SharedImageLeaf TaggedAdjacency
open FourMaskSound
abbrev Tag := Fin 16

def entryKey (t l : Tag) := 16*t.val+l.val

def partner (t l : Tag) :=
  (#["""+','.join(map(str,table))+"""] : Array Nat)[entryKey t l]?.getD 256

private def rowOK (t : Tag) := ∀ l u k : Tag, t.val ≠ 0 → u.val ≠ 0 → t ≠ u →
  pairOK 65534 t l u k = true → partner t l = entryKey u k

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

"""
for i in range(16):src+=f'private theorem row{i} : rowOK {i} := by decide +kernel\n'
src+="""
/-- At every ordinary selector, the two independent incident tags and their
inverse labels obey a matching: one end label fixes the other end label. -/
theorem unique_partner (t : Tag) : rowOK t := by
  match t with
"""
for i in range(16):src+=f'  | ⟨{i},_⟩ => exact row{i}\n'
src+="""  | ⟨n+16,h⟩ => omega

theorem joint_selector : ∀ (t u : Tag), t.val ≠ 0 → u.val ≠ 0 → t ≠ u →
    ∃ f : Tag, 0 < f.val ∧ charBit f t = true ∧ charBit f u = true := by decide +kernel

/-- A nonempty set whose indicator has even incident parity at every
selected operand is impossible on a saturated selector of the physical trace. -/
theorem no_closed (rs : List Row) (ks : List LinVec) [DecidableEq LinVec]
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Tag) (nz : 0<f.val) (sat : (active rs f ks).length=32)
    (w : Cube (active rs f ks).length) (i : Fin (active rs f ks).length)
    (nonempty : w i=true)
    (closed : act (transpose (adjacency (active rs f ks) f rs)) w = fun _ => false) : False := by
  let M := adjacency (active rs f ks) f rs
  let X := directions (active rs f ks)
  have factor := (factorization rs f (active rs f ks) (active_cover rs f ks cover)).trans (forms f)
  have eq := SaturatedIncidence.square_inverse sat f nz M X factor (unit i)
  have h := congrArg (dot w) eq
  rw [dot_act, closed] at h
  have one : dot w (unit i) = w i := by
    unfold dot
    calc
      _ = parity (finList _) (fun j => (i==j) && w j) := by
        apply parity_congr
        intro j _
        exact Bool.and_comm _ _
      _ = _ := by exact SharedImageComponents.parity_single i w
  simp [dot,one,nonempty] at h

#print axioms unique_partner
#print axioms no_closed
end Matmul4x4.Proofs.ClosedPairClass
"""
# parity_single's public declaration belongs to the module which provides it.
(root:=work.parent/'candidate/lean/Matmul4x4/Proofs'/'ClosedPairClass.lean').write_text(src)
