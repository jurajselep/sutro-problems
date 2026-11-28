import Matmul4x4.Proofs.RankLossGates
import Matmul4x4.Proofs.RankLossPivots

namespace Matmul4x4.Proofs.SquareCut

open Spec Pigeonhole Algebra SpaceTime TierDecomp FourUse LoomisWhitney
open CutwidthM1 DependencyPaths RankLossGates RankLossPivots SuffixTrace

/-- Eliminate the critical product from the contraction quotient using a
    coefficient functional which is zero on the linear and output demands. -/
def corrected (base : Poly → Nat → Bool) (extra : Poly → Bool)
    (seed : Nat → Bool) (v : Poly) (j : Nat) : Bool :=
  bxor (base v j) (extra v && seed j)

private theorem corrected_additive
    (op : Poly → Poly → Poly) (base : Poly → Nat → Bool) (extra : Poly → Bool)
    (seed : Nat → Bool)
    (hb : ∀ x y, base (op x y) = portSpace.add (base x) (base y))
    (he : ∀ x y, extra (op x y) = bxor (extra x) (extra y)) :
    ∀ x y, corrected base extra seed (op x y) =
      portSpace.add (corrected base extra seed x) (corrected base extra seed y) := by
  intro x y
  funext j
  simp only [corrected, hb, he, portSpace]
  cases base x j <;> cases base y j <;> cases extra x <;> cases extra y <;>
    cases seed j <;> rfl

theorem coeff_add (mon : Monom) (x y : Poly) :
    coeffMod2 mon (polyAdd x y) = bxor (coeffMod2 mon x) (coeffMod2 mon y) :=
  coeffMod2_polyAddSign mon x y 1 intOdd_one_mul

theorem coeff_sub (mon : Monom) (x y : Poly) :
    coeffMod2 mon (polySub x y) = bxor (coeffMod2 mon x) (coeffMod2 mon y) :=
  coeffMod2_polyAddSign mon x y (-1) intOdd_neg

private theorem square_monom (k : Nat) (x y : Monom)
    (hx : x.length = 1) (hy : y.length = 1) :
    (monomMul x y == [k,k]) = ((x == [k]) && (y == [k])) := by
  obtain ⟨x, rfl⟩ : ∃ a, x = [a] := by
    cases x with
    | nil => simp at hx
    | cons a t => cases t with
      | nil => exact ⟨a,rfl⟩
      | cons b t => simp at hx
  obtain ⟨y, rfl⟩ : ∃ a, y = [a] := by
    cases y with
    | nil => simp at hy
    | cons a t => cases t with
      | nil => exact ⟨a,rfl⟩
      | cons b t => simp at hy
  rw [monomMul_singletons]
  split <;> simp [Bool.and_comm]

private theorem inner_square (k : Nat) (x : Monom) (c : Int) (q : Poly)
    (hx : x.length = 1) (hq : ∀ t ∈ q, t.1.length = 1) :
    q.foldr (fun t b => bxor ((monomMul x t.1 == [k,k]) &&
      (intOdd c && intOdd t.2)) b) false =
      (((x == [k]) && intOdd c) && coeffMod2 [k] q) := by
  induction q with
  | nil => simp
  | cons t rest ih =>
    obtain ⟨y,d⟩ := t
    have hy := hq (y,d) (List.Mem.head _)
    simp only [List.foldr_cons, coeffMod2_cons]
    rw [square_monom k x y hx hy, ih (fun t ht => hq t (List.Mem.tail _ ht))]
    cases (x == [k]) <;> cases (y == [k]) <;> cases intOdd c <;>
      cases intOdd d <;> cases coeffMod2 [k] rest <;> rfl

private theorem outer_square (k : Nat) (p q acc : Poly)
    (hp : ∀ t ∈ p, t.1.length = 1) (hq : ∀ t ∈ q, t.1.length = 1) :
    coeffMod2 [k,k] (p.foldl (fun acc x =>
      q.foldl (fun acc y => polyInsert (monomMul x.1 y.1) (x.2 * y.2) acc) acc) acc) =
        bxor (coeffMod2 [k,k] acc) (coeffMod2 [k] p && coeffMod2 [k] q) := by
  induction p generalizing acc with
  | nil => simp [bxor_false]
  | cons t rest ih =>
    obtain ⟨x,c⟩ := t
    have hx := hp (x,c) (List.Mem.head _)
    simp only [List.foldl_cons, coeffMod2_cons]
    rw [ih _ (fun t ht => hp t (List.Mem.tail _ ht)), inner_mul_foldl, inner_square k x c q hx hq]
    cases coeffMod2 [k,k] acc <;> cases (x == [k]) <;> cases intOdd c <;>
      cases coeffMod2 [k] rest <;> cases coeffMod2 [k] q <;> rfl

/-- The square coefficient detects a coordinate present in both actual factors. -/
theorem square_product (k : Nat) {x y z : Poly}
    (hx : ValidDeg x) (hy : ValidDeg y) (h : polyMulChecked x y = some z) :
    coeffMod2 [k,k] z = (coeffMod2 [k] x && coeffMod2 [k] y) := by
  cases x with
  | nil =>
    simp [polyMulChecked] at h
    subst z
    rfl
  | cons a xs =>
    cases y with
    | nil =>
      simp [polyMulChecked] at h
      subst z
      simp
    | cons b ys =>
      have hleft := maxDeg_ge_mem (p := a :: xs) (List.Mem.head xs)
      have hright := maxDeg_ge_mem (p := b :: ys) (List.Mem.head ys)
      have ha := (hx a (List.Mem.head xs)).1
      have hb := (hy b (List.Mem.head ys)).1
      simp only [polyMulChecked, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true,
        ite_false] at h
      split at h
      · contradiction
      · rename_i hdeg
        obtain rfl := Option.some.inj h
        simpa [false_bxor] using outer_square k (a :: xs) (b :: ys) []
          (fun t ht => by
            have := (hx t ht).1
            have := maxDeg_ge_mem ht
            omega)
          (fun t ht => by
            have := (hy t ht).1
            have := maxDeg_ge_mem ht
            omega)

/-- If a separator also sees the critical head product while killing all later
    products and all demanded values, the head is no longer a free seed.
    In particular a square coefficient can certify 36 simultaneous cut ports. -/
theorem reads_of_critical_separator (p : Program) (S : Nat)
    (dual : LinVec → Bool) (hzero : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hnonzero : ∃ u, dual (unitVec u) = true)
    (extra : Poly → Bool)
    (haddExtra : ∀ x y, extra (polyAdd x y) = bxor (extra x) (extra y))
    (hsubExtra : ∀ x y, extra (polySub x y) = bxor (extra x) (extra y))
    (head : Inst) (tail : List Inst) {m next f : Mem} {c cn cf : Nat}
    (hstep : stepInst m c head = some (next,cn))
    (hr : runOps next cn tail = some (f,cf))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (clean : List LinVec)
    (hfull : ∀ u, InSpan linXorMod clean (unitVec u))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (hhead : extra ((memGet next (instDst head)).getD []) = true)
    (htail : ∀ pre i rest m₁ m₂ c₁ c₂, tail = pre ++ i :: rest →
      runOps next cn pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      isMulInst i = true → ∀ v, memGet m₂ (instDst i) = some v → extra v = false)
    (hsource : ∀ u ∈ clean, ∃ pre i rest m₁ c₁ a v,
      head :: tail = pre ++ i :: rest ∧ runOps m c pre = some (m₁,c₁) ∧
      a ∈ instSrcs i ∧ memGet m₁ a = some v ∧ qOfPoly v = qZero ∧
      extra v = false ∧ lOfPoly v = u)
    (houtput : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v → extra v = false) :
    36 - S ≤ countGt S (allSrcs (head :: tail)) + exitReadsAbove S p := by
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hzero hnonzero
  let base := rankLossProjection dual coord
  let seed := base ((memGet next (instDst head)).getD [])
  let project := corrected base extra seed
  have hr' : runOps m c (head :: tail) = some (f,cf) := by simpa [runOps,hstep] using hr
  have hgate : ∀ pre i rest m₁ m₂ c₁ c₂, head :: tail = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts project [] i m₁ m₂ := by
    intro pre i rest m₁ m₂ c₁ c₂ he hp hs hi v hv
    have zero : project v = portSpace.zero := by
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl,rfl⟩ := hp
        rw [hstep, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl,rfl⟩ := hs
        simp [hv] at hhead
        funext j
        simp [project, corrected, seed, hv, hhead, portSpace, bxor_self]
      | cons j pre =>
        simp only [List.cons_append,List.cons.injEq] at he
        obtain ⟨rfl,he⟩ := he
        simp only [runOps,hstep] at hp
        have hextra := htail pre i rest _ _ _ _ he hp hs hi v hv
        have hlocal := runOps_preserves_validDeg pre hp (stepInst_preserves_validDeg hdeg hstep)
        have hbase : base v = portSpace.zero := by
          cases i with
          | mul d x y =>
            exact product_projects_zero dual coord hzero hadd hlocal hs
              (fun a w ha hw hq => hkill _ (he ▸ read_mem pre rest hp hs ha hw hq)) hv
          | add | sub | copy => contradiction
        funext j
        simp [project, corrected, hextra, hbase, portSpace, bxor_false]
    rw [zero]
    exact inSpan_zero portSpace []
  have hrank := certified_suffix_reads p (head :: tail) S 36 project
    (corrected_additive polyAdd base extra seed (rankLossProjection_add dual coord hadd) haddExtra)
    (corrected_additive polySub base extra seed (rankLossProjection_sub dual coord hadd) hsubExtra)
    [] hr' (collectOutputs_props p.outputs hcol).2.1 hgate
    witnesses witnesses_len witnesses_pivot (by
      intro gs hf hreads
      apply witnesses_span p hcol dual coord row col hcols _ hfull gs
      · intro u hu
        obtain ⟨pre,i,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,hx,rfl⟩ := hsource _ hu
        have h := hreads pre i rest m₁ c₁ a v he hp ha hv
        have equal : project v = linearPorts (lOfPoly v) := by
          funext j
          by_cases hj : j < 32
          · simp [project, corrected, hx, base, hj, rankLossProjection, linearPorts, bxor_false]
          · simp only [project, corrected, hx, Bool.false_and, bxor_false,
              base, rankLossProjection, linearPorts, dite_eq_right hj, hq]
            split
            · exact hzero
            · rfl
        rwa [equal] at h
      · intro a ha v hv
        have hx := houtput a ha v hv
        have equal : project v = rankLossProjection dual coord v := by
          funext j
          change bxor (base v j) (extra v && seed j) = base v j
          rw [hx, Bool.false_and, bxor_false]
        rw [← equal]
        exact hf a ha v hv)
  simpa using hrank

/-- When a coordinate disappears from the tail's pure reads, a head
    multiplication that uses it in both factors forces one extra cut port. -/
theorem reads_of_coordinate_square (p : Program) (S : Nat) (k : Fin 32)
    (d x y : Nat) (tail : List Inst) {m next f : Mem} {c cn cf : Nat}
    (hstep : stepInst m c (.mul d x y) = some (next,cn))
    (hr : runOps next cn tail = some (f,cf))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (clean : List LinVec)
    (hfull : ∀ u, InSpan linXorMod clean (unitVec u))
    (hkill : ∀ u ∈ pureReads next tail, u k = false)
    (hboth : ∀ a v, a ∈ instSrcs (.mul d x y) → memGet m a = some v → lOfPoly v k = true)
    (hsource : ∀ u ∈ clean, ∃ pre i rest m₁ c₁ a v,
      .mul d x y :: tail = pre ++ i :: rest ∧ runOps m c pre = some (m₁,c₁) ∧
      a ∈ instSrcs i ∧ memGet m₁ a = some v ∧ qOfPoly v = qZero ∧
      coeffMod2 [k.val,k.val] v = false ∧ lOfPoly v = u)
    (houtput : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v → coeffMod2 [k.val,k.val] v = false) :
    36 - S ≤ countGt S (allSrcs (.mul d x y :: tail)) + exitReadsAbove S p := by
  apply reads_of_critical_separator p S (fun u => u k) rfl (fun _ _ => rfl)
    ⟨k, by simp [unitVec]⟩ (coeffMod2 [k.val,k.val])
    (coeff_add _) (coeff_sub _) _ tail hstep hr hdeg hcol clean hfull hkill
  · obtain ⟨u,w,z,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hstep
    simp only [instDst, memGet_memSet_eq, Option.getD_some]
    rw [square_product k.val (hdeg x u hu) (hdeg y w hw) hprod]
    change (lOfPoly u k && lOfPoly w k) = true
    rw [hboth _ _ (by simp [instSrcs]) hu, hboth _ _ (by simp [instSrcs]) hw]
    rfl
  · intro pre i rest m₁ m₂ c₁ c₂ he hp hs hi v hv
    cases i with
    | mul dst s t =>
      have hd := runOps_preserves_validDeg pre hp (stepInst_preserves_validDeg hdeg hstep)
      obtain ⟨u,w,z,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      subst v
      rw [square_product k.val (hd _ _ hu) (hd _ _ hw) hprod]
      cases hu' : coeffMod2 [k.val] u
      · rfl
      · cases hw' : coeffMod2 [k.val] w
        · rfl
        · have hn : maxDeg u ≤ 1 := by
            unfold polyMulChecked at hprod
            have hnu : u ≠ [] := by intro e; simp [e] at hu'
            have hnw : w ≠ [] := by intro e; simp [e] at hw'
            have hmw : 1 ≤ maxDeg w := by
              cases w with
              | nil => contradiction
              | cons a rest =>
                exact Nat.le_trans ((hd _ _ hw a (List.Mem.head _)).1)
                  (maxDeg_ge_mem (List.Mem.head rest))
            have hnempty : (u.isEmpty || w.isEmpty) = false := by
              cases u <;> cases w <;> simp_all
            simp only [hnempty, Bool.false_eq_true, ite_false] at hprod
            split at hprod <;> first | contradiction | omega
          have hit := read_mem pre rest hp hs
            (by simp [instSrcs] : s ∈ instSrcs (.mul dst s t)) hu
            (qOfPoly_eq_zero_of_maxDeg_le_one hn)
          rw [← he] at hit
          have hk := hkill _ hit
          exact by simp [lOfPoly, hu'] at hk
    | add | sub | copy => contradiction
  · exact hsource
  · exact houtput

end Matmul4x4.Proofs.SquareCut
