import Matmul4x4.Proofs.PhysicalPointLines
namespace Matmul4x4.Proofs.SelectorSaturation
open Pigeonhole Algebra CharacterRows CharacterIntersection DirectionInventory MatchingEndpoints

def regular : List F → Prop
  | [a] => a ≠ 0
  | [a,b] => a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b
  | _ => False

def weight (xs : List F) := total (fun f => b2n (xs.any (charBit f)))

private theorem short1 : ∀ a : F, weight [a] ≤ 8 ∧ (weight [a] = 8 → a ≠ 0) := by
  decide +kernel
private theorem short2 : ∀ a b : F, weight [a,b] ≤ 12 ∧
    (weight [a,b] = 12 → a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) := by
  set_option maxRecDepth 16000 in decide +kernel

private theorem bounded (xs : List F) : weight xs ≤ 15 := by
  have invisible : ∀ t : F, charBit 0 t = false := by decide +kernel
  have h : sumList (fun f => b2n (xs.any (charBit f))) (finList 16) ≤
      sumList (fun f : F => if f = 0 then 0 else 1) (finList 16) := by
    apply sumList_le
    intro f _
    by_cases hz : f = 0
    · subst f; simp [invisible,b2n]
    · simp [hz,b2n]; split <;> omega
  have limit : sumList (fun f : F => if f=0 then 0 else 1) (finList 16)=15 := by decide +kernel
  exact limit ▸ h

theorem local_bound (xs : List F) : weight xs ≤ 4*xs.length+4 ∧
    (weight xs = 4*xs.length+4 → regular xs) := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,tail⟩⟩⟩
  · change weight [] ≤ 4 ∧ (weight [] = 4 → False)
    decide +kernel
  · exact short1 a
  · exact short2 a b
  · have h := bounded (a::b::c::tail)
    simp only [List.length_cons,regular]
    constructor <;> omega

private theorem tight {α : Type} (xs : List α) (g h : α → Nat)
    (le : ∀ x∈xs,g x ≤ h x) (eq : sumList g xs = sumList h xs) :
    ∀ x∈xs,g x = h x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tt := le a (List.Mem.head _)
    have rest (x) (hx : x∈xs) := le x (List.mem_cons_of_mem _ hx)
    have small := sumList_le g h xs rest
    simp only [sumList_cons] at eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · exact ih rest (by omega) x hx

private theorem swap (vs : List (List F)) :
    total (occupancy vs) = sumList weight vs := by
  induction vs with
  | nil => change total (fun _ => 0) = 0; decide +kernel
  | cons a vs ih =>
    change sumList (fun f => b2n (a.any (charBit f)) + occupancy vs f) (finList 16) = _
    rw [sumList_add]
    change weight a + total (occupancy vs) = _
    rw [ih,sumList_cons]

private theorem budget (vs : List (List F)) :
    sumList (fun xs => 4*xs.length+4) vs = 4*sumList List.length vs + 4*vs.length := by
  induction vs with
  | nil => rfl
  | cons a vs ih => simp only [sumList_cons,List.length_cons]; omega

/-- Equality of the aggregate budget forces both every selector occupancy and every
local star, including nonzero singletons and independent doubletons. -/
theorem saturate (vs : List (List F)) (lower : F → Nat)
    (floors : ∀ f, lower f ≤ occupancy vs f)
    (balanced : total lower = 4*sumList List.length vs + 4*vs.length) :
    (∀ f, occupancy vs f = lower f) ∧ (∀ xs∈vs, regular xs) := by
  have a := sumList_le lower (occupancy vs) (finList 16) (fun f _ => floors f)
  have b := sumList_le weight (fun xs => 4*xs.length+4) vs (fun xs _ => (local_bound xs).1)
  change total lower ≤ total (occupancy vs) at a
  have both := swap vs
  have rhs := budget vs
  constructor
  · intro f
    apply Eq.symm
    apply tight (finList 16) lower (occupancy vs) (fun x _ => floors x) (by change total lower = total (occupancy vs); omega)
    exact mem_finList f
  · intro xs hx
    apply (local_bound xs).2
    exact tight vs weight _ (fun x _ => (local_bound x).1) (by omega) xs hx

theorem h1738 (vs : List (List F)) (degrees : sumList List.length vs=72) (directions : vs.length=51)
    (floors : ∀ f, floor1738 f ≤ occupancy vs f) :
    (∀ f, occupancy vs f=floor1738 f) ∧ (∀ xs∈vs, regular xs) := by
  apply saturate vs floor1738 floors
  rw [degrees,directions]
  decide +kernel

#print axioms h1738


open TaggedAdjacency GlobalEndpointBudget
private theorem mapped {α β : Type} (xs : List α) (g : α → β) (h : β → Nat) :
    sumList h (xs.map g) = sumList (fun x => h (g x)) xs := by
  induction xs <;> simp [sumList, *]

def physicalTags [DecidableEq LinVec] (rs : List Row) (ks : List LinVec) :=
  ks.map (fun x => (ends rs x).map Prod.fst)

private theorem occupancy_eq [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (nd : ks.Nodup) (f : F) :
    occupancy (physicalTags rs ks) f = (active rs f ks).length := by
  simp only [occupancy,physicalTags,mapped,tags_eq,active,active_filter ks _ nd]
  rw [←count_indicator]
  rfl

/-- Six high selector inequalities, together with 36 products and 51 directions,
force the exact physical inventories and every ordinary selector matching equation. -/
theorem physical_saturation [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (nd : ks.Nodup) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (products : rs.length=36) (directions : ks.length=51)
    (high : ∀ f : F, (1738:Nat).testBit f.val=true → 34≤(active rs f ks).length) :
    (∀ f, occupancy (physicalTags rs ks) f=floor1738 f) ∧
    (∀ x∈ks, regular ((ends rs x).map Prod.fst)) ∧
    (∀ x∈ks, ∀ f : F, 0<f.val → (1738:Nat).testBit f.val=false →
      parity (ends rs x) (bit f)=(ends rs x).any (visible f)) := by
  have totalDeg : sumList List.length (physicalTags rs ks)=72 := by
    simp only [physicalTags,mapped,tags_eq]
    rw [degree_total ks rs nd cover,products]
  have lower (f : F) : floor1738 f ≤ occupancy (physicalTags rs ks) f := by
    rw [occupancy_eq rs ks nd]
    unfold floor1738
    split
    · omega
    · rename_i nz
      have hf : 0<f.val := by omega
      cases h : (1738:Nat).testBit f.val with
      | true => exact high f h
      | false =>
        change 32 ≤ _
        obtain ⟨_,ab,ba⟩ := f16Mat_invertible f hf
        apply invertible_mat4_imDim_32 ab ba
        intro i
        rw [←forms]
        exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have ⟨spectrum,shape⟩ := h1738 _ totalDeg (by simpa [physicalTags] using directions) lower
  refine ⟨spectrum,fun x hx => shape _ (List.mem_map_of_mem hx),?_⟩
  intro x hx f hf ordinary
  apply local_match rs ks nd cover forms f hf _ x hx
  rw [←occupancy_eq rs ks nd,spectrum]
  simp [floor1738,ordinary,b2n,Nat.ne_of_gt hf]

#print axioms physical_saturation


def allowed (es : List Label) : Bool := (finList 16).all (fun f =>
  f.val==0 || (1738:Nat).testBit f.val || (parity es (bit f) == es.any (visible f)))

private theorem short_of_regular (xs : List F) (h : regular xs) : xs.length=1 ∨ xs.length=2 := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,tail⟩⟩⟩ <;> simp_all [regular]

private theorem counts (vs : List (List F)) (small : ∀ xs∈vs, xs.length=1 ∨ xs.length=2) :
    (vs.filter (fun xs => xs.length==1)).length + (vs.filter (fun xs => xs.length==2)).length = vs.length ∧
    (vs.filter (fun xs => xs.length==1)).length + 2*(vs.filter (fun xs => xs.length==2)).length = sumList List.length vs := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    have tail := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    rcases small a (List.Mem.head _) with h|h <;> simp [h] <;> omega

theorem physical_options [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (nd : ks.Nodup) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (products : rs.length=36) (directions : ks.length=51)
    (high : ∀ f : F, (1738:Nat).testBit f.val=true → 34≤(active rs f ks).length) :
    (∀ x∈ks, regular ((ends rs x).map Prod.fst) ∧ allowed (ends rs x)=true) ∧
    ((physicalTags rs ks).filter (fun xs => xs.length==1)).length=30 ∧
    ((physicalTags rs ks).filter (fun xs => xs.length==2)).length=21 ∧
    (∀ t : F, 0<t.val →
      2*sumList (PhysicalPointLines.leaf t) (physicalTags rs ks) +
        sumList (PhysicalPointLines.line t) (physicalTags rs ks)=target t ∧
      2*(rs.filter (fun r => r.tag==t)).length + sumList (PhysicalPointLines.leaf t) (physicalTags rs ks) +
        sumList (PhysicalPointLines.third t) (physicalTags rs ks)=target t) := by
  obtain ⟨spectrum,shape,matching⟩ := physical_saturation rs ks nd cover forms products directions high
  have small (xs) (hx : xs∈physicalTags rs ks) : xs.length=1 ∨ xs.length=2 := by
    change xs ∈ ks.map (fun x => (ends rs x).map Prod.fst) at hx
    obtain ⟨x,hkey,rfl⟩ := List.mem_map.mp hx
    exact short_of_regular _ (shape x hkey)
  obtain ⟨count,degreeCount⟩ := counts (physicalTags rs ks) small
  have n : (physicalTags rs ks).length=51 := by simpa [physicalTags] using directions
  have d : sumList List.length (physicalTags rs ks)=72 := by
    simp only [physicalTags,mapped,tags_eq]
    rw [degree_total ks rs nd cover,products]
  rw [n] at count
  rw [d] at degreeCount
  have totals {a b : Nat} (h : a+b=51) (d : a+2*b=72) : a=30 ∧ b=21 := by omega
  obtain ⟨leafTotal,pairTotal⟩ := totals count degreeCount
  refine ⟨?_,leafTotal,pairTotal,?_⟩
  · intro x hx
    refine ⟨shape x hx,List.all_eq_true.mpr ?_⟩
    intro f _
    by_cases hz : f.val=0
    · simp [hz]
    · cases hh : (1738:Nat).testBit f.val with
      | true => simp
      | false => simp [matching x hx f (by omega) hh]
  · intro t nz
    exact PhysicalPointLines.physical rs ks nd cover _ rfl small spectrum t nz

#print axioms physical_options
end Matmul4x4.Proofs.SelectorSaturation
