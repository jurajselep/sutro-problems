private theorem keepBatch_lt (pay : LinVec → Prop) (xs : List LinVec)
    (x : LinVec) (hx : x ∈ xs) (hpay : pay x) :
    (keepBatch pay xs).length < xs.length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : pay y
    · simp [keepBatch, h]
      exact keepBatch_le _ _
    · have hy : x ∈ ys := (List.mem_cons.mp hx).resolve_left (fun e => h (e ▸ hpay))
      simpa [keepBatch, h] using ih hy

/-- The charged batch strictly shrinks when a pending exact-product
direction is restored and required by the suffix. -/
theorem reentry_payment {S : Nat} {out : List Nat} {rest : List Inst} {i : Inst}
    {m next : Mem} {cost : Nat} {past : List LinVec} {pending : LinVec → Prop} {x : LinVec}
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m 0 i = some (next,cost))
    (prior : x ∈ past) (loss : pending x)
    (before : ¬cheapPresent S m x) (after : cheapPresent S next x)
    (demand : required next rest out x) :
    (keepBatch (payment S out rest m next i past pending) (stepTokens S out rest m next i)).length <
      (stepTokens S out rest m next i).length :=
  keepBatch_lt _ _ _ (entry_token hdeg hs before after) ⟨prior,loss,before,Or.inr ⟨after,demand⟩⟩

/-- The charged batch strictly shrinks when a pending direction is read
from an expensive source of an exact product. -/
theorem exact_read_payment {S a b d : Nat} {out : List Nat} {rest : List Inst}
    {m next : Mem} {v w z : Poly} {past : List LinVec} {pending : LinVec → Prop} {x : LinVec}
    (prior : x ∈ past) (loss : pending x)
    (absent : ¬cheapPresent S m x) (nonzero : x ≠ vZero) (ha : 0 < a)
    (hv : memGet m a = some v) (hw : memGet m b = some w)
    (hz : memGet next d = some z) (hl : lOfPoly v = x) (hq : isQZero v)
    (exactProduct : d ∈ qLiveExactBefore next rest out ∧ qOfPoly z ≠ qZero) :
    (keepBatch (payment S out rest m next (.mul d a b) past pending)
      (stepTokens S out rest m next (.mul d a b))).length <
      (stepTokens S out rest m next (.mul d a b)).length :=
  keepBatch_lt _ _ _ (absent_exact_token absent nonzero ha hv hw hz hl hq exactProduct)
    ⟨prior,loss,absent,Or.inl rfl⟩

-- A resident operand always has a surviving entry at the next boundary.
private theorem retained_present {S : Nat} {out : List Nat} {rest : List Inst} {i : Inst}
    {m next : Mem} {cost : Nat} {past : List LinVec} {pending : LinVec → Prop} {x : LinVec}
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m 0 i = some (next,cost))
    (prefix : cheapPresent S m x → x ∈ past)
    (after : cheapPresent S next x) :
    x ∈ past ++ keepBatch (payment S out rest m next i past pending)
      (stepTokens S out rest m next i) := by
  by_cases h : cheapPresent S m x
  · exact List.mem_append_left _ (prefix h)
  · apply List.mem_append.mpr
    exact keepBatch_covers past _ _ (fun _ hp => hp.1) x (entry_token hdeg hs h after)

