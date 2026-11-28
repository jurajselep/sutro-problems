import Matmul4x4.Proofs.FiveMajor52Data
import Matmul4x4.Proofs.MajorLeafWeights

namespace Matmul4x4.Proofs.FiveMajor52
open MajorLeafTables MajorLeafCatalogue Pigeonhole
abbrev F := Fin 16

def score (q a : Nat) : Nat :=
  pop ((q % 65536) &&& a) + pop (((q >>> 16) % 65536) &&& a) +
  pop (((q >>> 32) % 65536) &&& a) + pop (((q >>> 48) % 65536) &&& a)

def coeff (q : Nat) (f : F) : Nat :=
  (q.testBit f.val).toNat + (q.testBit (16+f.val)).toNat +
  (q.testBit (32+f.val)).toNat + (q.testBit (48+f.val)).toNat

def demand (m : Major) (q : Nat) :=
  sumList (fun f : F => coeff q f * (if has m f then 34 else 32)) points

private def code (m : Major) : Nat :=
  (((entries[m.q0.val+16*m.q1.val]?.getD []).find?
    (fun x => x % 256 == m.q2.val+16*m.q3.val)).getD 0) >>> 8

private def verifies (m : Major) : Bool :=
  let r := code m
  let q := r >>> 18
  let a := r % 64
  let g := (r >>> 6) % 64
  let p := (r >>> 12) % 64
  let total := score q 65534
  decide (coeff q 0 = 0 ∧ a ≤ g ∧ 30*a + 4*g + 17*p + total < demand m q) &&
    points.all (fun t => decide (score q (seen t) ≤ g) &&
      (!(tags m).testBit t.val || decide (score q (seen t) ≤ a))) &&
    points.all (fun t => points.all (fun u => decide (score q (seen t ||| seen u) ≤ p)))

private def atPop (n : Nat) := points.filter (fun f => decide (pop4 f.val=n))

private def page (a : F) : Bool :=
  if a.val % 2 != 0 then true else
  points.all fun b => points.all fun c =>
    if pop4 a.val + pop4 b.val + pop4 c.val > 5 then true else
    (atPop (5-pop4 a.val-pop4 b.val-pop4 c.val)).all fun d => verifies ⟨a,b,c,d⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 200000000

private theorem page0 : page 0 = true := by decide +kernel
private theorem page2 : page 2 = true := by decide +kernel
private theorem page4 : page 4 = true := by decide +kernel
private theorem page6 : page 6 = true := by decide +kernel
private theorem page8 : page 8 = true := by decide +kernel
private theorem page10 : page 10 = true := by decide +kernel
private theorem page12 : page 12 = true := by decide +kernel
private theorem page14 : page 14 = true := by decide +kernel

theorem cut (m : Major) (h0 : has m 0=false) (h5 : size m=5) :
    ∃ (q a g p : Nat), coeff q 0=0 ∧ a≤g ∧
      30*a+4*g+17*p+score q 65534 < demand m q ∧
      (∀ t : F, score q (seen t)≤g) ∧
      (∀ t : F, (tags m).testBit t.val=true → score q (seen t)≤a) ∧
      ∀ t u : F, score q (seen t ||| seen u)≤p := by
  obtain ⟨a,b,c,d⟩ := m
  change a.val.testBit 0 = false at h0
  rw [Nat.testBit_zero] at h0
  have even : a.val % 2 = 0 := by
    simp only [decide_eq_false_iff_not] at h0
    omega
  have pages : ∀ f : F, f.val % 2=0 → page f=true := by
    have vals : ∀ f : F, f.val%2=0 →
        f=0 ∨ f=2 ∨ f=4 ∨ f=6 ∨ f=8 ∨ f=10 ∨ f=12 ∨ f=14 := by decide
    intro f hf
    rcases vals f hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [page0,page2,page4,page6,page8,page10,page12,page14]
  have cover := pages a even
  change pop4 a.val+pop4 b.val+pop4 c.val+pop4 d.val=5 at h5
  have lb : ¬5 < pop4 a.val + pop4 b.val + pop4 c.val := by omega
  simp only [page,even,Nat.zero_ne_ofNat,bne_self_eq_false,ite_false] at cover
  have branch := List.all_eq_true.mp (List.all_eq_true.mp cover b (all_points b)) c (all_points c)
  simp only [gt_iff_lt,lb,ite_false] at branch
  have hd : d ∈ atPop (5-pop4 a.val-pop4 b.val-pop4 c.val) :=
    List.mem_filter.mpr ⟨all_points d, decide_eq_true (by omega)⟩
  have checked := List.all_eq_true.mp branch d hd
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨zero,le,strict⟩,leaf⟩,pair⟩ := checked
  refine ⟨_,_,_,_,zero,le,strict,?_,?_,?_⟩
  · intro t
    exact (Bool.and_eq_true.mp (List.all_eq_true.mp leaf t (all_points t))).1 |> of_decide_eq_true
  · intro t ht
    have h := (Bool.and_eq_true.mp (List.all_eq_true.mp leaf t (all_points t))).2
    simpa [ht] using h
  · intro t u
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp pair t (all_points t)) u (all_points u))

end Matmul4x4.Proofs.FiveMajor52
