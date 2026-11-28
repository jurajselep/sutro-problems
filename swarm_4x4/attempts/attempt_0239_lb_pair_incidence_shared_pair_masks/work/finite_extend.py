from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/MajorLeafFailureWeights.lean')
s=p.read_text().replace('private theorem three_cuts','private theorem leaf_caps').replace('three_cuts.','leaf_caps.')
s=s.replace('private def cutCheck (m : Major) : Bool :=','private def fourCheck (m : Major) : Bool :=')
a=s.index('private def page ')
b=s.index('/-- Number of failures',a)
s=s[:a]+'''private def page (n : Nat) (check : Major → Bool) (a : F) : Bool :=
  (suffixes (n-pop4 a.val)).all fun b =>
    (suffixes (n-pop4 a.val-pop4 b.val)).all fun c =>
    (points.filter (fun d => pop4 d.val = n-pop4 a.val-pop4 b.val-pop4 c.val)).all fun d =>
      check ⟨a,b,c,d⟩

private theorem checked (n : Nat) (check : Major → Bool)
    (pages : points.all (page n check) = true) (m : Major) (h : size m = n) : check m = true := by
  obtain ⟨a,b,c,d⟩ := m
  change pop4 a.val + pop4 b.val + pop4 c.val + pop4 d.val = n at h
  have ha := List.all_eq_true.mp pages a (all_points a)
  have hb : b ∈ suffixes (n-pop4 a.val) :=
    List.mem_filter.mpr ⟨all_points b, decide_eq_true (by omega)⟩
  have hc : c ∈ suffixes (n-pop4 a.val-pop4 b.val) :=
    List.mem_filter.mpr ⟨all_points c, decide_eq_true (by omega)⟩
  have hd : d ∈ points.filter (fun j => pop4 j.val = n-pop4 a.val-pop4 b.val-pop4 c.val) :=
    List.mem_filter.mpr ⟨all_points d, decide_eq_true (by omega)⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ha b hb) c hc) d hd

private theorem fourPages : points.all (page 4 fourCheck) = true := by decide +kernel

'''+s[b:]
s=s.replace('have cert := checked m h','have cert := checked 4 fourCheck fourPages m h').replace('[cutCheck,zero','[fourCheck,zero')
i=s.index('#print axioms')
s=s[:i]+'''private def cuts : List Nat := [27388,55154,48526]

private def disjointCut (m : Major) (q : Nat) : Bool :=
  points.all (fun f => !q.testBit f.val || !has m f)

private def threeCheck (m : Major) : Bool :=
  m.q0.val % 2 != 0 || pop (orthogonal (tags m)) != 1 || cuts.any (disjointCut m)

private theorem threePages : points.all (page 3 threeCheck) = true := by decide +kernel

private theorem cut_params : ∀ q ∈ cuts,
    pop q = 10 ∧ (∀ f : F, q.testBit f.val=true → 0<f.val) ∧
    (∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) := by
  intro q h
  simp [cuts] at h
  rcases h with e|e|e <;> subst q <;> decide +kernel

/-- A three-major mask with just one annihilator is disjoint from one of the
three fixed ten-character cuts. Its leaves pay the same local failure charge. -/
theorem three_singleton_cut (m : Major) (h0 : has m 0=false)
    (h3 : size m=3) (ha : pop (orthogonal (tags m))=1) :
    ∃ q : Nat, pop q=10 ∧ (∀ f : F, q.testBit f.val=true → 0<f.val) ∧
      (∀ f : F, q.testBit f.val=true → has m f=false) ∧
      (∀ t l : F, pop (q &&& seen t) ≤ 4 + cutFailures q t l) ∧
      (∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) := by
  have zero : m.q0.val % 2 = 0 := by
    change m.q0.val.testBit 0 = false at h0
    rw [Nat.testBit_zero] at h0
    simp only [decide_eq_false_iff_not] at h0
    omega
  have cert := checked 3 threeCheck threePages m h3
  have existsCut : cuts.any (disjointCut m) = true := by simpa [threeCheck,zero,ha] using cert
  obtain ⟨q,hq,disjoint⟩ := List.any_eq_true.mp existsCut
  obtain ⟨n,pos,pair⟩ := cut_params q hq
  refine ⟨q,n,pos,fun f hit => ?_,?_,pair⟩
  · simpa [hit] using List.all_eq_true.mp disjoint f (all_points f)
  · simp [cuts] at hq
    rcases hq with e|e|e
    · rw [e]; exact leaf_caps.1
    · rw [e]; exact leaf_caps.2.1
    · rw [e]; exact leaf_caps.2.2

'''+s[i:]
p.write_text(s)
