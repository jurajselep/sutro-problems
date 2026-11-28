import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.CutWindows

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.DependencyPaths

private theorem countGt_eq_zero (S : Nat) (xs : List Nat)
    (h : ∀ a ∈ xs, a ≤ S) : countGt S xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.Mem.tail a hb))
    unfold countGt at ht ⊢
    simpa [sumList, b2n, show ¬ S < a by omega] using ht

private theorem live_width_in_window (S : Nat) (window : List Inst) (sinks carry : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c window = some (f, cf))
    (hsink : ∀ a ∈ sinks, 1 ≤ a) (hcarry : ∀ a ∈ carry, 1 ≤ a)
    (hpersist : ∀ a ∈ sinks, S < a → a ∉ window.map instDst →
      a ∈ allSrcs window ∨ a ∈ carry) :
    (liveTau window sinks).length ≤ S + countGt S (allSrcs window) + countGt S carry := by
  let cheapSinks := sinks.filter (fun a => decide (a ≤ S))
  let ports := allSrcs window ++ carry ++ cheapSinks
  have hsub : ∀ a ∈ liveTau window sinks, a ∈ dedupNat ports := by
    intro a ha
    have h := (mem_dedupNat _).mp ha
    apply (mem_dedupNat _).mpr
    unfold liveAt at h
    rcases List.mem_append.mp h with hread | hfinal
    · exact List.mem_append_left _ (List.mem_append_left _ (readBeforeWrite_sub_allSrcs _ hread))
    · obtain ⟨hexit, hwritten⟩ := mem_filter_imp _ hfinal
      by_cases hcheap : a ≤ S
      · exact List.mem_append_right _ (mem_filter_of _ hexit (decide_eq_true hcheap))
      · apply List.mem_append_left
        exact List.mem_append.mpr (hpersist a hexit (by omega) (of_decide_eq_true hwritten))
  have hlen := noDup_sublist_le 0 (noDup_dedupNat (liveAt window sinks)) hsub
  have hpos : ∀ a ∈ dedupNat ports, 1 ≤ a := by
    intro a ha
    rcases List.mem_append.mp ((mem_dedupNat _).mp ha) with hread | hfinal
    · rcases List.mem_append.mp hread with hs | hc
      · exact allSrcs_pos_of_runOps window hr a hs
      · exact hcarry a hc
    · exact hsink a (mem_filter_imp _ hfinal).1
  have hcheap : countGt S cheapSinks = 0 :=
    countGt_eq_zero S cheapSinks (fun _ ha => of_decide_eq_true (mem_filter_imp _ ha).2)
  have hbound := countGt_ge_sub S _ hpos (noDup_dedupNat ports)
  have hdedup := countGt_dedupNat_le S ports
  have hports : countGt S ports = countGt S (allSrcs window) + countGt S carry := by
    simp [ports, countGt_append, hcheap]
  rw [hports] at hdedup
  change (liveTau window sinks).length ≤ (dedupNat ports).length at hlen
  omega

/-- Rank demanded by a window can be charged to reads inside that window.
    A high sink carried unchanged through the window can be granted free.
    Products are certified at their actual steps, including recomputations. -/
theorem certified_window_reads (S n : Nat) (window : List Inst) (sinks carry : List Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List (Nat → Bool))
    {m f : Mem} {c cf : Nat} (hr : runOps m c window = some (f, cf))
    (hsink : ∀ a ∈ sinks, 1 ≤ a) (hcarry : ∀ a ∈ carry, 1 ≤ a)
    (hpersist : ∀ a ∈ sinks, S < a → a ∉ window.map instDst →
      a ∈ allSrcs window ∨ a ∈ carry)
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      window = pre ++ i :: rest → runOps m c pre = some (m₁, c₁) →
      stepInst m₁ c₁ i = some (m₂, c₂) → MulPorts project seeds i m₁ m₂)
    (witnesses : List (Nat → Bool)) (hlen : witnesses.length = n)
    (hpiv : ∀ i j, i < n → j < n → nthDef portSpace.zero witnesses i j = (i == j))
    (hcert : ∀ gs : List (Nat → Bool),
      (∀ a ∈ sinks, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
      (∀ pre i rest m₁ c₁ a v, window = pre ++ i :: rest →
        runOps m c pre = some (m₁, c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        InSpan portSpace gs (project v)) →
      ∀ w ∈ witnesses, InSpan portSpace gs w) :
    n ≤ (liveTau window sinks).length + seeds.length ∧
      n - (S + seeds.length + countGt S carry) ≤ countGt S (allSrcs window) := by
  let gs := (liveTau window sinks).map (fun a => project ((memGet m a).getD [])) ++ seeds
  obtain ⟨hfinal, hreads⟩ := replay_ports project hadd hsub seeds gs
    (fun _ h => List.mem_append_right _ h) window sinks hr hgate (by
      intro a ha v hv
      apply inSpan_mem portSpace gs
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr ha, by simp [hv]⟩)
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa only [hlen] using hpiv)
    (hcert gs hfinal hreads)
  have hwidth := live_width_in_window S window sinks carry hr hsink hcarry hpersist
  simp only [hlen, gs, List.length_append, List.length_map] at hdim
  exact ⟨hdim, by omega⟩

/-- A dual witness that detects a demanded port and kills every other live
    value and every suffix product forces the indicated address to be live. -/
theorem detected_address_live (after : List Inst) (sinks : List Nat) (address : Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    {m f : Mem} {c cf : Nat} (hr : runOps m c after = some (f, cf))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      after = pre ++ i :: rest → runOps m c pre = some (m₁, c₁) →
      stepInst m₁ c₁ i = some (m₂, c₂) → MulPorts project [] i m₁ m₂)
    (hkill : ∀ a ∈ liveAt after sinks, a ≠ address →
      ∀ v, memGet m a = some v → project v = portSpace.zero)
    (hdetect :
      (∀ a ∈ sinks, ∀ v, memGet f a = some v → project v = portSpace.zero) →
      (∀ pre i rest m₁ c₁ a v, after = pre ++ i :: rest →
        runOps m c pre = some (m₁, c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        project v = portSpace.zero) → False) :
    address ∈ liveAt after sinks := by
  classical
  apply Classical.byContradiction
  intro hmissing
  obtain ⟨hfinal, hreads⟩ := replay_ports project hadd hsub [] []
    (fun _ h => h) after sinks hr hgate (by
      intro a ha v hv
      have hne : a ≠ address := fun e => hmissing (e ▸ ha)
      rw [hkill a ha hne v hv]
      exact inSpan_zero portSpace [])
  exact hdetect
    (fun a ha v hv => by
      obtain ⟨_, _, he⟩ := hfinal a ha v hv
      exact he.symm)
    (fun pre i rest m₁ c₁ a v he hr₁ ha hv => by
      obtain ⟨_, _, hz⟩ := hreads pre i rest m₁ c₁ a v he hr₁ ha hv
      exact hz.symm)

/-- A selected live version that is overwritten in the window must pay an
    instruction read within the window. It cannot pay at a later cut. -/
theorem live_overwritten_read (window tail : List Inst) (sinks : List Nat) {a : Nat}
    (hlive : a ∈ liveAt (window ++ tail) sinks)
    (hw : a ∈ window.map instDst) : a ∈ allSrcs window := by
  induction window with
  | nil => cases hw
  | cons i rest ih =>
    have hprefix : a ∈ readBeforeWrite ((i :: rest) ++ tail) := by
      rcases List.mem_append.mp hlive with h | h
      · exact h
      · exact False.elim ((of_decide_eq_true (mem_filter_imp _ h).2)
          (List.mem_map.mpr (by
            obtain ⟨j, hj, hjd⟩ := List.mem_map.mp hw
            exact ⟨j, List.mem_append_left _ hj, hjd⟩)))
    simp only [List.cons_append, readBeforeWrite, List.mem_append] at hprefix
    rcases hprefix with hsrc | hcont
    · exact List.mem_append_left _ hsrc
    · obtain ⟨hread, hne⟩ := mem_filter_imp _ hcont
      have hrest : a ∈ rest.map instDst := by
        rcases List.mem_cons.mp hw with he | ht
        · exact False.elim ((of_decide_eq_true hne) he)
        · exact ht
      exact List.mem_append_right _ (ih (List.mem_append_left _ hread) hrest)

/-- Distinct high addresses with detected versions that die inside a window
    consume distinct read occurrences within that window. -/
theorem overwritten_ports_charge (S : Nat) (window tail : List Inst)
    (sinks selected : List Nat) (hn : NoDup selected)
    (hhigh : ∀ a ∈ selected, S < a)
    (hlive : ∀ a ∈ selected, a ∈ liveAt (window ++ tail) sinks)
    (hw : ∀ a ∈ selected, a ∈ window.map instDst) :
    selected.length ≤ countGt S (allSrcs window) := by
  rw [← Matmul4x4.Proofs.FourUse.filter_gt_len_eq_countGt]
  apply noDup_sublist_le 0 hn
  intro a ha
  exact List.mem_filter.mpr
    ⟨live_overwritten_read window tail sinks (hlive a ha) (hw a ha), decide_eq_true (hhigh a ha)⟩

private theorem allSrcs_append (first second : List Inst) :
    allSrcs (first ++ second) = allSrcs first ++ allSrcs second := by
  induction first with
  | nil => rfl
  | cons i rest ih => simp [allSrcs, ih, List.append_assoc]

/-- A high read of a version born after the cut is additional to the
    entire cut reserve, even if that address also had a live cut value. -/
theorem fresh_version_read_adds_to_width (S : Nat) (window : List Inst)
    (reader : Inst) (tail : List Inst) (sinks : List Nat) {a : Nat}
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c (window ++ reader :: tail) = some (f, cf))
    (hsink : ∀ b ∈ sinks, 1 ≤ b) (hhigh : S < a)
    (hw : a ∈ window.map instDst) (hreader : a ∈ instSrcs reader) :
    (liveTau (window ++ reader :: tail) sinks).length + 1 ≤
      S + countGt S (allSrcs (window ++ reader :: tail)) + countGt S sinks := by
  obtain ⟨left, right, hsplit⟩ := List.append_of_mem hreader
  let post := window ++ reader :: tail
  let ports := allSrcs window ++ (left ++ right) ++ allSrcs tail ++ sinks
  have hsub : ∀ b ∈ liveTau post sinks, b ∈ ports := by
    intro b hb
    have hlive := (mem_dedupNat _).mp hb
    by_cases he : b = a
    · subst b
      have h := live_overwritten_read window (reader :: tail) sinks hlive hw
      simp [ports, h]
    · have h := liveAt_sub_allSrcs_append_outs post sinks hlive
      simp only [post, allSrcs_append, allSrcs, hsplit, List.mem_append, List.mem_cons] at h
      simp only [ports, List.mem_append]
      grind
  have hlen := noDup_sublist_le 0 (noDup_dedupNat (liveAt post sinks))
    (ys := dedupNat ports) (fun b hb => (mem_dedupNat _).mpr (hsub b hb))
  have hpos : ∀ b ∈ dedupNat ports, 1 ≤ b := by
    intro b hb
    have hm := (mem_dedupNat _).mp hb
    simp only [ports, List.mem_append] at hm
    rcases hm with ((h | h) | h) | h
    · exact allSrcs_pos_of_runOps post hr b (by
        simp [post, allSrcs_append, h])
    · exact allSrcs_pos_of_runOps post hr b (by
        simp only [post, allSrcs_append, allSrcs, hsplit, List.mem_append,
          List.mem_cons] at *
        grind)
    · exact allSrcs_pos_of_runOps post hr b (by
        simp [post, allSrcs_append, allSrcs, h])
    · exact hsink b h
  have hbound := countGt_ge_sub S _ hpos (noDup_dedupNat ports)
  have hdedup := countGt_dedupNat_le S ports
  have hprice : countGt S ports + 1 = countGt S (allSrcs post) + countGt S sinks := by
    simp only [ports, post, allSrcs_append, allSrcs, hsplit, countGt_append]
    have he : countGt S (a :: right) = 1 + countGt S right := by
      simp only [countGt, sumList, b2n, decide_eq_true hhigh, ite_true]
    rw [he]
    omega
  change (liveTau post sinks).length ≤ (dedupNat ports).length at hlen
  change (liveTau post sinks).length + 1 ≤ S + countGt S (allSrcs post) + countGt S sinks
  omega

end Matmul4x4.Proofs.CutWindows
