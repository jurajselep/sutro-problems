from pathlib import Path
ref = Path("work/TypedFinalCuts.reference").read_text()
core = Path("work/Core.lean").read_text().rsplit("end Matmul4x4",1)[0]
def section(a,b):
    return ref[ref.index(a):ref.index(b)]
core += """private theorem needs_subset (ls qs : List Nat) (ops : List Inst) {a : Nat} :
    (a ∈ (needs ls qs ops).1 ∨ a ∈ (needs ls qs ops).2) →
      a ∈ entering (ls ++ qs) ops := by
  induction ops with
  | nil => simpa [needs, entering] using
      (show (a ∈ ls ∨ a ∈ qs) → (a ∈ ls ∨ a ∈ qs) from id)
  | cons i tail ih =>
    simp only [needs, entering, List.mem_append, retain, List.mem_filter]
    intro h
    rcases h with (h | ⟨h,hn⟩) | (h | ⟨h,hn⟩)
    · left
      split at h <;> simpa using h
    · exact Or.inr ⟨ih (Or.inl h),hn⟩
    · left
      split at h <;> simpa using h
    · exact Or.inr ⟨ih (Or.inr h),hn⟩

"""
core += section("private theorem entering_subset","private theorem entry_mem")
core += """private noncomputable def targetAddresses (p : Program) (ops suffix : List Inst) : List Nat :=
  (targets p ops suffix).map (fun idx => nthDef 0 p.outputs idx.val)

private noncomputable def addresses (p : Program) (ops suffix : List Inst) :
    List Nat × List Nat :=
  let (ls,qs) := needs [] (targetAddresses p ops suffix) ops
  (distinct ls, distinct qs)

private theorem isEntry {p : Program} {ops suffix : List Inst} {a : Nat}
    (ha : a ∈ (addresses p ops suffix).1 ∨ a ∈ (addresses p ops suffix).2) :
    a ∈ entering [] ops := by
  simp only [addresses, mem_distinct] at ha
  have h := needs_subset [] (targetAddresses p ops suffix) ops ha
  rcases entering_subset _ _ h with he | ⟨hk, hn⟩
  · exact he
  · simp only [List.nil_append, targetAddresses, List.mem_map] at hk
    obtain ⟨idx, hi, rfl⟩ := hk
    exact False.elim (hn (of_decide_eq_true (List.mem_filter.mp hi).2))

noncomputable def entryQuads (p : Program) (m : Mem) (ops suffix : List Inst) : List QuadForm :=
  ((myFilterMap (memGet m) (addresses p ops suffix).2).map qOfPoly).filter
    (fun q => decide (q ≠ qZero))

noncomputable def entryLinears (p : Program) (m : Mem) (ops suffix : List Inst) : List LinVec :=
  ((myFilterMap (memGet m) (addresses p ops suffix).1).map lOfPoly).filter
    (fun l => decide (l ≠ vZero))

theorem interval_span {p : Program} {m n f : Mem} {c d cf : Nat}
    (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    ∀ idx ∈ targets p ops suffix,
      Mixed (entryQuads p m ops suffix) (entryLinears p m ops suffix) (cOutIdx idx) := by
  obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
  intro idx hi
  obtain ⟨hfinal, _⟩ := List.mem_filter.mp hi
  have habsent := of_decide_eq_true (List.mem_filter.mp hfinal).2
  have hv := hout idx.val (by rw [hlen, expectedMatmulOutputs4_len]; exact idx.isLt)
  rw [runOps_not_dst_eq suffix ht habsent, ← expectedQuad idx] at hv ⊢
  have h := replay (qs := entryQuads p m ops suffix) (gs := entryLinears p m ops suffix)
    [] (targetAddresses p ops suffix) ops hr hd
    (by
      intro a v ha hm
      by_cases hz : lOfPoly v = vZero
      · rw [hz]; exact inSpan_zero linXorMod _
      · have haddr : a ∈ (addresses p ops suffix).1 := (mem_distinct _).mpr ha
        have hmem := mem_myFilterMap_of _ haddr hm
        exact inSpan_mem linXorMod _ (List.mem_filter.mpr
          ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩))
    (by
      intro a v ha hm
      by_cases hz : qOfPoly v = qZero
      · rw [hz]; exact mixedOfImage (fun _ => inSpan_zero linXorMod _)
      · have haddr : a ∈ (addresses p ops suffix).2 := (mem_distinct _).mpr ha
        have hmem := mem_myFilterMap_of _ haddr hm
        exact mixedOfEntry (List.mem_filter.mpr
          ⟨List.mem_map_of_mem hmem, decide_eq_true hz⟩))
  exact h.2 _ _ (List.mem_map_of_mem hi) hv

""".replace("rw [runOps_not_dst_eq suffix ht habsent, ← expectedQuad idx] at hv ⊢",
            "rw [runOps_not_dst_eq suffix ht habsent] at hv\n  rw [← expectedQuad idx]")
core += section("private noncomputable def qualifies","/-- Linear components provided")
core += """ /-- Linear components available from cheap entries or from quadratic-nonzero reads. -/
noncomputable def unchargedLinears (S : Nat) (p : Program) (m : Mem) (ops suffix : List Inst) : Nat :=
  ((addresses p ops suffix).1.filter (freeLinear S m)).length

/-- An expensive quadratic-free port is charged only for a distinct needed entry address. -/
noncomputable def paidLinears (S : Nat) (p : Program) (m : Mem) (ops suffix : List Inst) : Nat :=
  ((addresses p ops suffix).1.filter (qualifies isQZero S m)).length

""".lstrip()
core += section("private theorem linear_inventory","theorem entry_linear_charge")
core += """theorem paidLinears_le (S : Nat) (p : Program) (ops suffix : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf)) :
    paidLinears S p m ops suffix ≤ traceCount isQZero S m ops := by
  apply entry_addresses_charge isQZero S ops hr
  · exact noDup_filter _ (distinct_nodup _)
  · intro a ha
    obtain ⟨hx, hm⟩ := List.mem_filter.mp ha
    exact ⟨isEntry (Or.inl hx), hm⟩

"""
core += section("private def Rectangle","/-- The interval pays")
core += """ /-- High quadratic-free linear entries required by the outputs of the interval. -/
noncomputable def demand (S : Nat) (p : Program) (m : Mem) (ops suffix : List Inst) : Nat :=
  shapeFloor (targets p ops suffix) (entryQuads p m ops suffix).length -
    unchargedLinears S p m ops suffix

theorem interval_demand_le {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (ops suffix : List Inst) (hr : runOps m c ops = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    demand S p m ops suffix ≤ paidLinears S p m ops suffix := by
  have hnd : NoDup (targets p ops suffix) := noDup_filter _ (noDup_filter _ (noDup_finList 16))
  have hspan := interval_span ops suffix hr ht hd hc
  have hfloor := shape_floor_le
    (loomis_whitney_target_quotient _ _ _ hnd hspan : Rectangle _ _ _)
  have hinv := linear_inventory S m (addresses p ops suffix).1
  change (entryLinears p m ops suffix).length ≤
      unchargedLinears S p m ops suffix + paidLinears S p m ops suffix at hinv
  unfold demand
  omega

""".lstrip()
tail = ref[ref.index("/-- For any two distinct permanent-write ordinals"):].replace("TypedFinalCuts","SlicedFinalCuts")
tail = tail.replace("traceCount isQZero S init p.ops := by",
    """paidLinears S p init pre (mid ++ tail) + paidLinears S p m mid tail +
          paidLinears S p n tail [] ∧
      paidLinears S p init pre (mid ++ tail) + paidLinears S p m mid tail +
          paidLinears S p n tail [] ≤ traceCount isQZero S init p.ops := by""")
tail = tail.replace("  rw [he,List.append_assoc,hsum₁,hsum₂]\n  omega",
    """  constructor
  · omega
  · have hpaid₁ := paidLinears_le S p pre (mid ++ tail) hpre
    have hpaid₂ := paidLinears_le S p mid tail hmid
    have hpaid₃ := paidLinears_le S p tail [] htail
    rw [he,List.append_assoc,hsum₁,hsum₂]
    omega""")
p = Path("candidate/lean/Matmul4x4/Proofs/SlicedFinalCuts.lean")
p.write_text(core+tail)
