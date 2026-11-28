import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.SuffixReadSignatures

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.DependencyPaths

abbrev Signature := Nat → Bool

private theorem map_comb {α β : Type} (A : XorMod α) (B : XorMod β)
    (f : α → β) (hz : f A.zero = B.zero)
    (ha : ∀ x y, f (A.add x y) = B.add (f x) (f y))
    (gs : List α) (mask : Nat) :
    f (comb A gs mask) = comb B (gs.map f) mask := by
  induction gs generalizing mask with
  | nil => exact hz
  | cons x xs ih =>
    simp only [comb, List.map_cons]
    split
    · rw [ha, ih]
    · exact ih _

private theorem span_map {α β : Type} (A : XorMod α) (B : XorMod β)
    (f : α → β) (hz : f A.zero = B.zero)
    (ha : ∀ x y, f (A.add x y) = B.add (f x) (f y))
    (gs : List α) (v : α) (h : InSpan A gs v) :
    InSpan B (gs.map f) (f v) := by
  obtain ⟨mask, hmask, rfl⟩ := h
  exact ⟨mask, by simpa using hmask, (map_comb A B f hz ha gs mask).symm⟩

/-- A demand column separated from all other sites forces the named site. -/
theorem forced_site (sig : Nat → Signature) (used : List Nat) (site : Nat)
    (demand : Signature) (hd : InSpan portSpace (used.map sig) demand)
    (test : Signature → Bool) (hz : test portSpace.zero = false)
    (ha : ∀ x y, test (portSpace.add x y) = bxor (test x) (test y))
    (hsep : ∀ j ∈ used, j ≠ site → test (sig j) = false)
    (hnz : test demand = true) : site ∈ used := by
  by_cases he : site ∈ used
  · exact he
  obtain ⟨mask, _, hmask⟩ := hd
  have hzero : ∀ v ∈ used.map sig, test v = false := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact hsep j hj (fun eq => he (eq ▸ hj))
  have hf := eval_comb_false_of_all_false portSpace _ test hz ha hzero mask
  rw [hmask, hnz] at hf
  contradiction

private theorem filter_partition (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

/-- Credit the indispensable sites, then count independent demand columns
    after quotienting out their signatures. -/
theorem forced_sites_add_residual_rank
    (sig : Nat → Signature) (used forced : List Nat) (hn : forced.Nodup)
    (hf : forced ⊆ used) (project : Signature → Signature)
    (hz : project portSpace.zero = portSpace.zero)
    (ha : ∀ x y, project (portSpace.add x y) = portSpace.add (project x) (project y))
    (hkill : ∀ j ∈ forced, project (sig j) = portSpace.zero)
    (demands witnesses : List Signature)
    (hd : ∀ d ∈ demands, InSpan portSpace (used.map sig) d)
    (hw : ∀ w ∈ witnesses, InSpan portSpace (demands.map project) w)
    (hpiv : ∀ i j, i < witnesses.length → j < witnesses.length →
      nthDef portSpace.zero witnesses i j = (i == j)) :
    forced.length + witnesses.length ≤ used.length := by
  let seen := used.filter (fun j => forced.contains j)
  let rest := used.filter (fun j => !(forced.contains j))
  let cols := rest.map (fun j => project (sig j))
  have hseen : forced.length ≤ seen.length := by
    apply hn.length_le_of_subset
    intro j hj
    exact List.mem_filter.mpr ⟨hf hj, by simpa using hj⟩
  have hspan : ∀ d ∈ demands, InSpan portSpace cols (project d) := by
    intro d hmem
    apply inSpan_mono portSpace _ (gs2 := cols) _ (span_map portSpace portSpace project hz ha _ _ (hd d hmem))
    intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    by_cases h : j ∈ forced
    · rw [hkill j h]
      exact inSpan_zero portSpace cols
    · apply inSpan_mem portSpace cols
      exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, by simpa using h⟩, rfl⟩
  have hdim : witnesses.length ≤ cols.length := by
    apply pivots_le_length portSpace cols witnesses (fun j v => v j)
      (fun _ => rfl) (fun _ _ _ => rfl) hpiv
    intro w hwmem
    apply inSpan_mono portSpace _ (gs2 := cols) _ (hw w hwmem)
    intro v hv
    obtain ⟨d, hmem, rfl⟩ := List.mem_map.mp hv
    exact hspan d hmem
  have hpart : seen.length + rest.length = used.length :=
    filter_partition (fun j => forced.contains j) used
  have hlen : cols.length = rest.length := List.length_map _
  omega

/-- Several alternative reads can have the same signature. Count an
    indispensable class once, then charge the residual demand rank. -/
theorem forced_classes_add_residual_rank
    (group : Nat → Nat) (sig : Nat → Signature)
    (used classes : List Nat) (hn : classes.Nodup)
    (demands witnesses : List Signature)
    (hd : ∀ d ∈ demands, InSpan portSpace ((used.map group).map sig) d)
    (hnecessary : ∀ g ∈ classes, ∃ d ∈ demands, ∃ test : Signature → Bool,
      test portSpace.zero = false ∧
      (∀ x y, test (portSpace.add x y) = bxor (test x) (test y)) ∧
      (∀ j ∈ used, group j ≠ g → test (sig (group j)) = false) ∧ test d = true)
    (project : Signature → Signature)
    (hz : project portSpace.zero = portSpace.zero)
    (ha : ∀ x y, project (portSpace.add x y) = portSpace.add (project x) (project y))
    (hkill : ∀ j ∈ classes, project (sig j) = portSpace.zero)
    (hw : ∀ w ∈ witnesses, InSpan portSpace (demands.map project) w)
    (hpiv : ∀ i j, i < witnesses.length → j < witnesses.length →
      nthDef portSpace.zero witnesses i j = (i == j)) :
    classes.length + witnesses.length ≤ used.length := by
  have hc : classes ⊆ used.map group := by
    intro g hg
    obtain ⟨d, hdm, test, ht0, htadd, htsep, htnz⟩ := hnecessary g hg
    apply forced_site sig (used.map group) g d (hd d hdm) test ht0 htadd _ htnz
    intro k hk hne
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact htsep j hj hne
  simpa using forced_sites_add_residual_rank sig (used.map group) classes hn
    hc project hz ha hkill demands witnesses hd hw hpiv

/-- A paid site outside the demand space uses a further dimension. In
    the equality branch, every demand-annihilating functional must also
    annihilate each paid site's signature. -/
theorem separating_site_adds_one
    (sig : Nat → Signature) (used : List Nat) (site : Nat) (hs : site ∈ used)
    (ws : List Signature)
    (hw : ∀ w ∈ ws, InSpan portSpace (used.map sig) w)
    (hpiv : ∀ i j, i < ws.length → j < ws.length →
      nthDef portSpace.zero ws i j = (i == j))
    (test : Signature → Bool) (hz : test portSpace.zero = false)
    (ha : ∀ x y, test (portSpace.add x y) = bxor (test x) (test y))
    (hkill : ∀ w ∈ ws, test w = false)
    (hsite : test (sig site) = true) :
    ws.length + 1 ≤ used.length := by
  let cols := used.map sig
  let ext := ws ++ [sig site]
  let evalBit (j : Nat) (v : Signature) :=
    if j < ws.length then bxor (v j) (test v && sig site j) else test v
  have hlen : ext.length = ws.length + 1 := by simp [ext]
  have hspan : ∀ w ∈ ext, InSpan portSpace cols w := by
    intro w h
    rcases List.mem_append.mp h with hl | hr
    · exact hw w hl
    · have eq : w = sig site := by simpa using hr
      subst w
      exact inSpan_mem portSpace cols (List.mem_map.mpr ⟨site,hs,rfl⟩)
  have hbound := pivots_le_length portSpace cols ext evalBit (by
    intro j
    by_cases hj : j < ws.length
    · simp only [evalBit, hj, ite_true, hz]
      rfl
    · simp [evalBit, hj, hz]) (by
    intro j x y
    by_cases hj : j < ws.length
    · simp only [evalBit, hj, ite_true, ha]
      change bxor (bxor (x j) (y j)) (bxor (test x) (test y) && sig site j) =
        bxor (bxor (x j) (test x && sig site j)) (bxor (y j) (test y && sig site j))
      cases x j <;> cases y j <;> cases test x <;> cases test y <;> cases sig site j <;> rfl
    · simp [evalBit, hj, ha]) (by
    intro i j hi hj
    rw [hlen] at hi hj
    by_cases hil : i < ws.length
    · rw [show nthDef portSpace.zero ext i = nthDef portSpace.zero ws i from
        Matmul4x4.Proofs.CutwidthM1.nthDef_append_left_cw _ _ _ _ hil]
      have hwi := hkill _ (nthDef_mem portSpace.zero ws i hil)
      by_cases hjl : j < ws.length
      · simp [evalBit, hjl, hwi, hpiv i j hil hjl, bxor_false]
      · simp [evalBit, hjl, hwi, show i ≠ j by omega]
    · have hie : i = ws.length := by omega
      have hsval : nthDef portSpace.zero ext i = sig site := by
        rw [Matmul4x4.Proofs.CutwidthM1.nthDef_append_right_cw _ _ _ _ (by omega : ws.length ≤ i),
          hie, Nat.sub_self]
        rfl
      rw [hsval]
      by_cases hjl : j < ws.length
      · simp [evalBit, hjl, hsite, bxor_self, show i ≠ j by omega]
      · simp [evalBit, hjl, hsite, show i = j by omega]) hspan
  simpa [hlen, cols] using hbound

end Matmul4x4.Proofs.SuffixReadSignatures
