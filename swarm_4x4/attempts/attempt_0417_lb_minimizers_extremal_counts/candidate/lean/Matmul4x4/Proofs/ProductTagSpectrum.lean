import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.ProductTagSpectrum

open Matmul4x4.Spec Algebra Pigeonhole SpaceTime TierDecomp

/-- A character selects the routed products that occur with odd coefficient. -/
def characterForm (products : List (LinVec × LinVec)) : QuadForm :=
  products.foldr (fun (u, v) q => qAdd (wedge u v) q) qZero

theorem character_dimension (products : List (LinVec × LinVec)) :
    ImDimLe (characterForm products) (2 * products.length) := by
  induction products with
  | nil => exact imDimLe_zero
  | cons pair rest ih =>
    obtain ⟨u, v⟩ := pair
    have h := imDimLe_add (imDimLe_wedge u v) ih
    exact (show 2 + 2 * rest.length = 2 * ((u, v) :: rest).length by simp; omega) ▸ h

theorem invertible_character_weight (products : List (LinVec × LinVec))
    {a b : Fin 4 → Fin 4 → Bool}
    (ab : ∀ i j, matMul4 a b i j = idMat4 i j)
    (ba : ∀ i j, matMul4 b a i j = idMat4 i j)
    (h : characterForm products = omegaMat4 a) :
    16 ≤ products.length := by
  obtain ⟨gs, hlen, hspan⟩ := character_dimension products
  rw [h] at hspan
  have hrank := invertible_mat4_imDim_32 ab ba gs hspan
  omega

/-- Quadratic routing in a single product coordinate. A multiplication has
    no routing sources and its independent coordinate is supplied as a seed. -/
structure Route where
  dst : Nat
  sources : List Nat
  seed : Bool

def parity (values : Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: rest => values a ^^ parity values rest

def step (r : Route) (m : Nat → Bool) : Nat → Bool :=
  fun a => if a = r.dst then r.seed ^^ parity m r.sources else m a

def demand (r : Route) (targets : List Nat) : List Nat :=
  (if parity (fun a => decide (a = r.dst)) targets then r.sources else []) ++
    targets.filter (fun a => decide (a ≠ r.dst))

def demandBefore (routes : List Route) (targets : List Nat) : List Nat :=
  routes.foldr demand targets

private theorem parity_append (m : Nat → Bool) (a b : List Nat) :
    parity m (a ++ b) = (parity m a ^^ parity m b) := by
  induction a with
  | nil => simp [parity]
  | cons x xs ih => simp [parity, ih]

private theorem parity_update (m : Nat → Bool) (dst : Nat) (value : Bool)
    (targets : List Nat) :
    parity (fun a => if a = dst then value else m a) targets =
      ((parity (fun a => decide (a = dst)) targets && value) ^^
        parity m (targets.filter (fun a => decide (a ≠ dst)))) := by
  induction targets with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = dst
    · subst x
      simp only [parity, List.filter_cons, ↓reduceIte, decide_true,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ih]
      cases value <;> cases parity (fun a => decide (a = dst)) xs <;>
        cases parity m (List.filter (fun a => decide (a ≠ dst)) xs) <;> decide
    · have comm : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by decide
      simpa [parity, h, ih] using comm (m x)
        (parity (fun a => decide (a = dst)) xs && value)
        (parity m (List.filter (fun a => decide (a ≠ dst)) xs))

theorem parity_step (r : Route) (m : Nat → Bool) (targets : List Nat) :
    parity (step r m) targets =
      ((parity (fun a => decide (a = r.dst)) targets && r.seed) ^^
        parity m (demand r targets)) := by
  unfold step demand
  rw [parity_update, parity_append]
  cases hb : parity (fun a => decide (a = r.dst)) targets <;>
    simp [parity]

/-- Equal demand at the cut suffices for equality at the end of a fixed suffix.
    Independent product seeds contribute equally on both executions. -/
theorem same_suffix (routes : List Route) (targets : List Nat) (m n : Nat → Bool)
    (h : parity m (demandBefore routes targets) = parity n (demandBefore routes targets)) :
    parity (routes.foldl (fun v r => step r v) m) targets =
      parity (routes.foldl (fun v r => step r v) n) targets := by
  induction routes generalizing m n with
  | nil => exact h
  | cons r rest ih =>
    apply ih
    rw [parity_step, parity_step]
    exact congrArg _ h

/-- A routing edit at a fixed destination cannot change a character whose
    original suffix gives even multiplicity to every edited destination. -/
inductive PreservesCharacter (targets : List Nat) :
    List Route → List Route → Prop
  | nil : PreservesCharacter targets [] []
  | cons {r s : Route} {rest changed : List Route}
      (hedit : r = s ∨ (r.dst = s.dst ∧
        parity (fun a => decide (a = r.dst)) (demandBefore rest targets) = false))
      (htail : PreservesCharacter targets rest changed) :
      PreservesCharacter targets (r :: rest) (s :: changed)

theorem preserves_character {targets : List Nat} {original edited : List Route}
    (h : PreservesCharacter targets original edited) (m : Nat → Bool) :
    parity (original.foldl (fun v r => step r v) m) targets =
      parity (edited.foldl (fun v r => step r v) m) targets := by
  induction h generalizing m with
  | nil => rfl
  | @cons r s rest changed hedge _ ih =>
    simp only [List.foldl_cons]
    rw [← ih (step s m)]
    apply same_suffix
    rcases hedge with rfl | ⟨dst, hz⟩
    · rfl
    · unfold step
      rw [← dst, parity_update, parity_update, hz]
      rfl

/-- The actual operand forms are kept separately from the routing sources. -/
structure ProductRoute where
  dst : Nat
  sources : List Nat
  product : Option (LinVec × LinVec)

def ProductRoute.project (r : ProductRoute) (u v : Fin 32) : Route :=
  ⟨r.dst, r.sources, match r.product with
    | none => false
    | some (a, b) => wedge a b u v⟩

def readQuadratic (m : Mem) (u v : Fin 32) : Nat → Bool :=
  fun a => (memGet m a).elim false (fun p => qOfPoly p u v)

private theorem xor_agrees (x y : Bool) : (x ^^ y) = bxor x y := by
  cases x <;> cases y <;> rfl

def Matches (i : Inst) (r : ProductRoute) : Prop :=
  r.dst = instDst i ∧
    match i with
    | .mul .. => r.sources = [] ∧ r.product.isSome = true
    | _ => r.sources = instSrcs i ∧ r.product.isNone = true

/-- Lift a successful read-before-write step, using a fresh seed at a product. -/
theorem step_route {i : Inst} {m n : Mem} {c d : Nat}
    (hvalid : ∀ a p, memGet m a = some p → ValidDeg p)
    (hs : stepInst m c i = some (n, d)) :
    ∃ r : ProductRoute, Matches i r ∧
      ∀ u v, step (r.project u v) (readQuadratic m u v) = readQuadratic n u v := by
  have other : ∀ a, a ≠ instDst i → memGet n a = memGet m a :=
    fun _ hn => stepInst_other_eq hs hn
  cases i with
  | copy dst src =>
    obtain ⟨p, hp, mem⟩ := stepInst_copy_inv hs
    refine ⟨⟨dst, [src], none⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro u v
    funext a
    by_cases h : a = dst
    · subst a
      simp [step, ProductRoute.project, parity, readQuadratic, hp, mem,
        memGet_memSet_eq]
    · simp [step, ProductRoute.project, h, readQuadratic, other a h]
  | add dst s t =>
    obtain ⟨p, q, hp, hq, mem⟩ := stepInst_add_inv hs
    refine ⟨⟨dst, [s, t], none⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro u v
    funext a
    by_cases h : a = dst
    · subst a
      simp [step, ProductRoute.project, parity, readQuadratic, hp, hq, mem,
        memGet_memSet_eq, qOfPoly_polyAdd, qAdd, xor_agrees, false_bxor, bxor_false]
    · simp [step, ProductRoute.project, h, readQuadratic, other a h]
  | sub dst s t =>
    obtain ⟨p, q, hp, hq, mem⟩ := stepInst_sub_inv hs
    refine ⟨⟨dst, [s, t], none⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro u v
    funext a
    by_cases h : a = dst
    · subst a
      simp [step, ProductRoute.project, parity, readQuadratic, hp, hq, mem,
        memGet_memSet_eq, qOfPoly_polySub, qAdd, xor_agrees, false_bxor, bxor_false]
    · simp [step, ProductRoute.project, h, readQuadratic, other a h]
  | mul dst s t =>
    obtain ⟨p, q, prod, hp, hq, hmul, mem⟩ := stepInst_mul_inv hs
    have wedgeEq := (polyMulChecked_props (hvalid s p hp) (hvalid t q hq) hmul).2.2.1
    refine ⟨⟨dst, [], some (lOfPoly p, lOfPoly q)⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro u v
    funext a
    by_cases h : a = dst
    · subst a
      simp [step, ProductRoute.project, parity, readQuadratic, mem,
        memGet_memSet_eq, wedgeEq]
    · simp [step, ProductRoute.project, h, readQuadratic, other a h]

inductive TraceMatches : List Inst → List ProductRoute → Prop
  | nil : TraceMatches [] []
  | cons : Matches i r → TraceMatches is rs → TraceMatches (i :: is) (r :: rs)

theorem trace_routes {ops : List Inst} {m n : Mem} {c d : Nat}
    (hvalid : ∀ a p, memGet m a = some p → ValidDeg p)
    (hr : runOps m c ops = some (n, d)) :
    ∃ rs : List ProductRoute, TraceMatches ops rs ∧
      ∀ u v, (rs.map (·.project u v)).foldl (fun x r => step r x)
          (readQuadratic m u v) = readQuadratic n u v := by
  induction ops generalizing m c with
  | nil =>
    have hm : m = n := by simpa [runOps] using congrArg (Option.map Prod.fst) hr
    exact ⟨[], .nil, by simp [hm]⟩
  | cons i rest ih =>
    simp only [runOps] at hr
    split at hr
    · rename_i m' c' hs
      obtain ⟨r, hm, hstep⟩ := step_route hvalid hs
      obtain ⟨rs, hmatch, hrest⟩ := ih (stepInst_preserves_validDeg hvalid hs) hr
      refine ⟨r :: rs, .cons hm hmatch, ?_⟩
      intro u v
      simp only [List.map_cons, List.foldl_cons, hstep, hrest]
    · contradiction

def ProductRoute.routeOnly (r : ProductRoute) : Route :=
  ⟨r.dst, r.sources, false⟩

/-- A physical product belongs to a character precisely when its destination
    has odd backward demand immediately after the write. -/
def selectedProducts (rs : List ProductRoute) (targets : List Nat) :
    List (LinVec × LinVec) :=
  match rs with
  | [] => []
  | r :: rest =>
    let future := demandBefore (rest.map ProductRoute.routeOnly) targets
    let tail := selectedProducts rest targets
    if parity (fun a => decide (a = r.dst)) future then
      match r.product with
      | none => tail
      | some p => p :: tail
    else tail

theorem routed_character (rs : List ProductRoute) (targets : List Nat)
    (m : Nat → Bool) (u v : Fin 32) :
    parity ((rs.map (·.project u v)).foldl (fun x r => step r x) m) targets =
      (characterForm (selectedProducts rs targets) u v ^^
        parity m (demandBefore (rs.map ProductRoute.routeOnly) targets)) := by
  induction rs generalizing m with
  | nil => simp [characterForm, selectedProducts, qZero, demandBefore]
  | cons r rest ih =>
    have sameDemand (r : ProductRoute) (ts : List Nat) :
        demand (r.project u v) ts = demand r.routeOnly ts := rfl
    simp only [List.map_cons, List.foldl_cons, ih, demandBefore, List.foldr_cons,
      parity_step, sameDemand, selectedProducts]
    let future := List.foldr demand targets (rest.map ProductRoute.routeOnly)
    change (_ ^^ ((parity (fun a => decide (a = r.dst)) future && _) ^^
      parity m (demand r.routeOnly future))) =
      (characterForm (if parity (fun a => decide (a = r.dst)) future then
        match r.product with
        | none => selectedProducts rest targets
        | some p => p :: selectedProducts rest targets
       else selectedProducts rest targets) u v ^^ parity m (demand r.routeOnly future))
    cases h : parity (fun a => decide (a = r.dst)) future
    · simp
    · cases hp : r.product with
      | none => simp [hp, ProductRoute.project]
      | some p =>
        obtain ⟨a, b⟩ := p
        have comm : ∀ a b c : Bool, (b ^^ (a ^^ c)) = ((a ^^ b) ^^ c) := by decide
        simpa [h, hp, ProductRoute.project, characterForm, qAdd, xor_agrees] using
          comm (wedge a b u v) (characterForm (selectedProducts rest targets) u v)
            (parity m (demand r.routeOnly future))

private def matrixBit (a : Fin 4 → Fin 4 → Bool) (k : Fin 16) : Bool :=
  a ⟨k.val / 4, by omega⟩ ⟨k.val % 4, by omega⟩

def characterTargets (outs : List Nat) (a : Fin 4 → Fin 4 → Bool) : List Nat :=
  ((finList 16).filter (matrixBit a)).map (fun k => nthDef 0 outs k.val)

theorem final_character (outs : List Nat) (a : Fin 4 → Fin 4 → Bool)
    (m : Mem) (u v : Fin 32)
    (h : ∀ k : Fin 16,
      readQuadratic m u v (nthDef 0 outs k.val) = cOutIdx k u v) :
    parity (readQuadratic m u v) (characterTargets outs a) = omegaMat4 a u v := by
  unfold characterTargets omegaMat4
  generalize finList 16 = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases hb : matrixBit a k
    · have hb' := hb
      unfold matrixBit at hb'
      simp [hb, hb', qAdd, qScale, false_bxor, ← ih]
    · have hb' := hb
      unfold matrixBit at hb'
      simp [hb, hb', qAdd, qScale, parity, h k,
        xor_agrees, ← ih, cOutIdx]

theorem parity_constant_false (as : List Nat) :
    parity (fun _ => false) as = false := by
  induction as with
  | nil => rfl
  | cons a rest ih => simp [parity, ih]

theorem final_output_quadratic {p : Program} {m : Mem} {c : Nat}
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (k : Fin 16) (u v : Fin 32) :
    readQuadratic m u v (nthDef 0 p.outputs k.val) = cOutIdx k u v := by
  obtain ⟨hlen, _, hget⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  have hbound : k.val < p.outputs.length := by rw [hlen]; exact k.isLt
  unfold readQuadratic
  rw [hget k.val hbound]
  have he := qOfPoly_expected (⟨k.val / 4, by omega⟩ : Fin 4)
    (⟨k.val % 4, by omega⟩ : Fin 4)
  change qOfPoly (nthDef [] (expectedMatmulOutputs 4)
    (4 * (k.val / 4) + k.val % 4)) = cOutIdx k at he
  rw [show 4 * (k.val / 4) + k.val % 4 = k.val by omega] at he
  exact congrFun (congrFun he u) v

theorem initial_quadratic_zero (p : Program) (u v : Fin 32) :
    readQuadratic (p.inputs.zip (symbolicInputs 4)) u v = fun _ => false := by
  funext a
  unfold readQuadratic
  cases hq : memGet (p.inputs.zip (symbolicInputs 4)) a with
  | none => rfl
  | some q =>
    have hz := (initMem_validDeg_and_qZero p.inputs a q hq).2
    simp [hz, qZero]

private theorem program_routed_evaluation (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List ProductRoute, TraceMatches p.ops rs ∧
      ∃ m : Mem, (∀ u v targets, characterForm (selectedProducts rs targets) u v =
        parity (readQuadratic m u v) targets) ∧
        ∀ (k : Fin 16) u v,
          readQuadratic m u v (nthDef 0 p.outputs k.val) = cOutIdx k u v := by
  obtain ⟨_, _, _, m, c, hr, hc⟩ := unpack_valid p hv
  obtain ⟨rs, hmatch, replay⟩ := trace_routes
    (fun a q h => (initMem_validDeg_and_qZero p.inputs a q h).1) hr
  refine ⟨rs, hmatch, m, ?_, ?_⟩
  · intro u v targets
    have eq := routed_character rs targets
      (readQuadratic (p.inputs.zip (symbolicInputs 4)) u v) u v
    rw [replay u v, initial_quadratic_zero p u v, parity_constant_false, Bool.xor_false] at eq
    exact eq.symm
  · exact final_output_quadratic hc

/-- One physical routing supplies all output characters on the same indexed products. -/
theorem program_character_expansion (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List ProductRoute, TraceMatches p.ops rs ∧
      ∀ a, characterForm (selectedProducts rs (characterTargets p.outputs a)) =
        omegaMat4 a := by
  obtain ⟨rs, hm, m, heval, hout⟩ := program_routed_evaluation p hv
  refine ⟨rs, hm, fun a => ?_⟩
  funext u v
  rw [heval]
  exact final_character p.outputs a m u v (fun k => hout k u v)

theorem program_output_weight (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List ProductRoute, TraceMatches p.ops rs ∧
      ∀ k : Fin 16, 4 ≤ (selectedProducts rs [nthDef 0 p.outputs k.val]).length := by
  obtain ⟨rs, hm, _, heval, hout⟩ := program_routed_evaluation p hv
  refine ⟨rs, hm, fun k => ?_⟩
  let products := selectedProducts rs [nthDef 0 p.outputs k.val]
  have he : characterForm products = cOutIdx k := by
    funext u v
    simpa [products, parity] using (heval u v [nthDef 0 p.outputs k.val]).trans
      (by simpa [parity] using hout k u v)
  change 4 ≤ products.length
  by_cases hlarge : 4 ≤ products.length
  · exact hlarge
  · have hr := character_dimension products
    rw [he] at hr
    exact False.elim (cOutIdx_not_imDimLe_7 k (imDimLe_mono (by omega) hr))

theorem program_invertible_character_weight (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List ProductRoute, TraceMatches p.ops rs ∧
      ∀ a b, (∀ i j, matMul4 a b i j = idMat4 i j) →
        (∀ i j, matMul4 b a i j = idMat4 i j) →
        16 ≤ (selectedProducts rs (characterTargets p.outputs a)).length := by
  obtain ⟨rs, hm, he⟩ := program_character_expansion p hv
  exact ⟨rs, hm, fun a _ ab ba => invertible_character_weight _ ab ba (he a)⟩

end Matmul4x4.Proofs.ProductTagSpectrum
