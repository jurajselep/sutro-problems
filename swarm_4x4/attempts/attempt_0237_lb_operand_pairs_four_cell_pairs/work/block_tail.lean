/-- Every subset of the four slice coordinates has at least as many incident
exact-product occurrences as coordinates. List multiplicity keeps distinct
physical multiplication events separate even if their wedges agree. -/
theorem slice_hall (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (u : Fin 32) (coords : List Nat) (nd : NoDup coords)
    (bounds : ∀ j ∈ coords, j < 4) :
    let gs := (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).map
      (fun w => wedge w.1 w.2)
    coords.length ≤ (gs.filter (incident (slice u) coords)).length := by
  intro gs
  apply coordinate_hall gs (slice u) (fun j => eval4_zero u j)
    (fun j x y => eval4_add u j (iota x u) (iota y u)) coords nd
    (fun s hs => outputAt u ⟨s, bounds s hs⟩)
  · intro s hs
    unfold outputAt
    split <;> exact ExactProducts.spans_outputs p hr hc _ _
  · intro s hs t ht
    exact slice_output u s t (bounds s hs) (bounds t ht)

/-- Coefficient of the k-th summand of the indicated output. -/
def block (k : Fin 4) (t : Nat) (g : QuadForm) : Bool :=
  if t < 16 then
    g ⟨4 * (t / 4) + k.val, by omega⟩ ⟨16 + 4 * k.val + t % 4, by omega⟩
  else false

private theorem block_pivot_table :
    (finList 4).all (fun k =>
      (finList 16).all (fun s =>
        (finList 16).all (fun t =>
          block k t.val (cOutIdx s) == (s.val == t.val)))) = true := by decide

/-- A fixed contraction index gives sixteen independent output coordinates.
Every subset must match to distinct physical products within this block. -/
theorem block_hall (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (k : Fin 4) (coords : List Nat) (nd : NoDup coords)
    (bounds : ∀ j ∈ coords, j < 16) :
    let gs := (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).map
      (fun w => wedge w.1 w.2)
    coords.length ≤ (gs.filter (incident (block k) coords)).length := by
  intro gs
  apply coordinate_hall gs (block k) _ _ coords nd
    (fun s hs => cOutIdx ⟨s, bounds s hs⟩)
  · intro j
    unfold block
    split <;> rfl
  · intro j x y
    unfold block
    split <;> rfl
  · intro s hs
    exact ExactProducts.spans_outputs p hr hc _ _
  · intro s hs t ht
    exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
      (forall_fin_of_all _ block_pivot_table k) ⟨s, bounds s hs⟩) ⟨t, bounds t ht⟩)

end Matmul4x4.Proofs.OperandEventHall
