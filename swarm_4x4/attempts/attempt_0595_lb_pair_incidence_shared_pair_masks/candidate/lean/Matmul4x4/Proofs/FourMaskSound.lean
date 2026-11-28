import Matmul4x4.Proofs.SaturatedLeafCoverage

namespace Matmul4x4.Proofs.FourMaskSound
open Pigeonhole MatchingEndpoints CharacterIntersection PhysicalEndpointCensus

abbrev F := Fin 16
def vmask (t : F) : Nat := (#[0,43690,52428,26214,61680,23130,15420,38550,65280,21930,13260,39270,4080,42330,49980,27030] : Array Nat)[t.val]?.getD 0
def dmask (h : F) : Nat := (#[0,18806,21480,6814,11736,25774,32304,14150,38204,56394,50900,36770,47332,61842,60172,41594] : Array Nat)[h.val]?.getD 0
def mmask (l : Label) := vmask l.1 &&& dmask l.2
def support : Vertex → Nat
  | [] => 0
  | l::ls => vmask l.1 ||| support ls
def matchWord : Vertex → Nat
  | [] => 0
  | l::ls => mmask l ^^^ matchWord ls

private theorem vtable : ∀ t f : F, (vmask t).testBit f.val = visible f (t,0) := by decide +kernel
private theorem mtable : ∀ t h f : F, (mmask (t,h)).testBit f.val = bit f (t,h) := by
  set_option maxRecDepth 16384 in decide +kernel

theorem support_at (es : Vertex) (f : F) : (support es).testBit f.val = es.any (visible f) := by
  induction es with
  | nil => simp [support]
  | cons l es ih =>
    simp only [support,Nat.testBit_or,ih,List.any_cons]
    rw [vtable]
    rfl

theorem match_at (es : Vertex) (f : F) : (matchWord es).testBit f.val = parity es (bit f) := by
  induction es with
  | nil => simp [matchWord]
  | cons l es ih =>
    simp only [matchWord,Nat.testBit_xor,mtable l.1 l.2 f,ih,parity_cons]
    cases bit f l <;> cases parity es (bit f) <;> rfl

def Compatible (low : Nat) (es : Vertex) := ((support es ^^^ matchWord es) &&& low) = 0
def Ordinary (vs : List Vertex) (low : Nat) :=
  ∀ f : F, low.testBit f.val = true → 0<f.val ∧ occupied vs f=32

theorem compatible (p : Nat) (vs : List Vertex) (a : Admissible p vs) (low : Nat)
    (small : low<65536) (ord : Ordinary vs low) (es : Vertex) (hm : es∈vs) : Compatible low es := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
  by_cases hi : i<16
  · let f : F := ⟨i,hi⟩
    cases h : low.testBit i with
    | false => simp [h]
    | true =>
      obtain ⟨hf,hocc⟩ := ord f h
      change (((support es).testBit f.val ^^ (matchWord es).testBit f.val) && true) = false
      rw [support_at,match_at,a.local_bits es hm f hf hocc]
      simp
  · have hp : 2^16 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small hp), Bool.and_false]

private theorem hit_count (fs : List F) (es : Vertex) :
    (fs.filter (fun f => (support es).testBit f.val)).length =
    sumList (fun f => b2n (es.any (visible f))) fs := by
  simp only [support_at, GlobalEndpointBudget.count_indicator]

def weight (mask : Nat) (fs : List F) := (fs.filter (fun f => mask.testBit f.val)).length

private theorem sum_vertices (vs : List Vertex) (fs : List F) :
    sumList (fun es => weight (support es) fs) vs = sumList (occupied vs) fs := by
  simp only [weight,hit_count]
  rw [EndpointStarBudget.swap]
  change _ = sumList (fun f => (vs.filter (fun es => es.any (visible f))).length) fs
  simp only [GlobalEndpointBudget.count_indicator]

private theorem sum_constant {α : Type} (xs : List α) (w : α → Nat) (n : Nat)
    (h : ∀ x∈xs, w x=n) : sumList w xs=n*xs.length := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList_cons,List.length_cons,h x (by simp),ih (fun y hy => h y (by simp [hy])),Nat.mul_succ]; omega

/-- Equal size lists of ordinary selectors have equal total occupancy. A pointwise
imbalance of even one unit at every leaf contradicts its positive multiplicity. -/
theorem balance (p : Nat) (vs : List Vertex) (a : Admissible p vs) (pos neg : List F)
    (len : pos.length=neg.length)
    (po : ∀ f∈pos, occupied vs f=32) (ne : ∀ f∈neg, occupied vs f=32)
    (localBound : ∀ es∈vs, weight (support es) neg + b2n (es.length==1) ≤ weight (support es) pos) : False := by
  have h := sumList_le _ _ vs localBound
  simp only [sumList_add,sum_vertices,GlobalEndpointBudget.count_indicator,sum_constant pos _ 32 po,
    sum_constant neg _ 32 ne,len] at h
  have empty : leaves vs=0 := by unfold leaves; omega
  have lf := a.leaf_count
  have prof := a.profile
  simp only [Cap448Physical.joinedProfiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at prof
  rcases prof with h|h|h|h <;> obtain ⟨_,_,_,_⟩ := h <;> omega

def leafOK (low : Nat) (t h : F) := ((vmask t ^^^ mmask (t,h)) &&& low) == 0
def pairOK (low : Nat) (t h u k : F) :=
  (((vmask t ||| vmask u) ^^^ (mmask (t,h) ^^^ mmask (u,k))) &&& low) == 0

theorem leaf_ok {low : Nat} {l : Label} (c : Compatible low [l]) : leafOK low l.1 l.2 = true := by
  simpa [Compatible,support,matchWord,leafOK] using c
theorem pair_ok {low : Nat} {a b : Label} (c : Compatible low [a,b]) : pairOK low a.1 a.2 b.1 b.2 = true := by
  simpa [Compatible,support,matchWord,pairOK] using c

end Matmul4x4.Proofs.FourMaskSound
