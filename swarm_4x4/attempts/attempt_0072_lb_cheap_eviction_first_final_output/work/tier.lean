/-- The imported value occupies a separate address. At any threshold below
    sixteen it consumes one exit slot or contributes a quadratic read. -/
theorem tight_reader_reserves_slot (p : Program) {f : Mem} {cf S : Nat}
    (hS : S ≤ 16)
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he4 : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops = 1)
    (ha : 3 * traceNonMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops +
      traceMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 95) :
    17 - S ≤ exitReadsAbove S p +
      traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨pre,first,between,seventh,tail,mid,cost,hops,_,_,_,_,_,_,hp,_,_,
      b,reader,t,m,c,hsite,hb,_,_,_,⟨a,v,hasrc,ha4,hav,haq,_,han⟩,_⟩ :=
    first_permanent_before_quadratic_read p hlen hpos hnd hr hc he4 hq ha
  obtain ⟨hout,houtpos,houtnd⟩ := noDup_outputs_of_valid hc
  unfold exitReadsAbove
  by_cases le : a ≤ S
  · have hcap := countGt_ge_sub S (a :: p.outputs) (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hm
      · omega
      · exact houtpos d hm) ⟨han,houtnd⟩
    simp [countGt, show ¬ S < a by omega, hout] at hcap
    omega
  · have hcap := countGt_ge_sub S p.outputs houtpos houtnd
    have hread : 1 ≤ readPredCount isQNonZero S m (instSrcs reader) := by
      generalize instSrcs reader = srcs at hasrc ⊢
      induction srcs with
      | nil => simp at hasrc
      | cons d ds ih =>
        rcases List.mem_cons.mp hasrc with rfl | hm
        · simp [readPredCount, sumList_cons, hav, show S < d by omega, haq]
        · have hh := ih hm
          simp only [readPredCount, sumList_cons] at hh ⊢
          omega
    rw [hops,hsite] at hr ⊢
    obtain ⟨mid',cost',hp',hs⟩ := runOps_append (pre ++ first :: between) (b ++ reader :: t) hr
    rw [hp] at hp'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hp')
    obtain ⟨m',c',hb',ht⟩ := runOps_append b (reader :: t) hs
    rw [hb] at hb'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [traceCount_append isQNonZero S _ _ hp hs,
      traceCount_append isQNonZero S _ _ hb ht, traceCount]
    omega

