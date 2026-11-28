import Matmul4x4.Proofs.LeafSurplusBudget

namespace Matmul4x4.Proofs.SevenCharacters
open Pigeonhole CharacterRows CharacterIntersection InverseLeaf Algebra
abbrev F := Fin 16
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private def triples : Nat := 0xeb7872d42db1fe5984e43952fdaf86a41831b96a65984754cb8f86c51f21d97dc3872632ea8ca7c51831fdafc9cb8ea8fc9ca7a41f21dc3b53ba2d42b96c64e43e91ed6fe5c64754ed6a65952e91eb7f73ba2632d97f73b53db1000000000000
private def onlyTags : Nat := 0x111b1718111111d1111111e11534111111116111f1111a11b1111819111111711161111111112f117118111d111111911e11111113c5111181191d11111111b111f111111111a21115111131114c1111131111c1141e1111141111511ce1111111112111a111161111a1f11121116111d117191b111111111111111111111111
private def choices : Nat := 0x4040000041484080405004000040004040400c004100001040448004444000014041000050401011c0410002409300045440101060603040c884440040400000414840000108408001184400030c404002084800010840000108800406084001010940001100502101090002011c4004150850206168a0488988440001084080405004800118448000100480001004800000088001200490001484c40610040100110480101014910011088200120484141010d040602488889444800010040000400000030c4080001004000000004000000800000000100004800403000001000200001000101100030002001200041c001010b06020488c0444000000004040400c40020848800000084000000840000008400200085000048844060008410001004010002851000108820032084414000c106070284888844840000008004100000001084080012004000000004002000800010000100104c00006000001010100001100201101010003012200081500301061e0204881c444000100001040448000010880900014841000048050000488100104c010000480140704801200058010100410100005c03200128034140890106064a058888484100004800444400004060840c406100404030000440600080006000014070480040600000606010004260010170a01000e06120004360010146660204c0a8444040600000140410001010940010011040100020041000100010101001200058006060100010001000120021011000100020012000504011011606100498cc5440100010000504010001100508010101400100010401000280011002010100410042600100120021000100010111000100010121004140010106060204cd884540010001011c041002101090091001108110003005100010811010100100005c0170a0100110001001110001011000100030013002518011011a07120598885c8110001000240930002011c4082001204020012008200320803012200320012800e061200020012000010121003001300020012000a1412103260a2208a889e4402001200045440100415085084141010041c00104414000c0815003034140890043600100504011004140010251801100a14121004140010247440304898885c0414001010606030206168a0d040602410b06020106070281061e020106064a014666020116061001060602011a071203260a2202474403010606020d8a8a4a41060602040c884444889884488889444488c0444488884484881c444588884844c0a8444498cc5444cd88454598885c88a889e444898885cd8a8a4a4488884444888844400404000000108408000100400000000400000080001000010000480040600000100010000100010110001000200120004140010106060204888844400000000

private def sole (a b : F) : F := ⟨(onlyTags >>> (4*(16*a.val+b.val)))%16, Nat.mod_lt _ (by decide)⟩
private def pick (a b t : F) : Fin 4 :=
  ⟨(choices >>> (32*(16*a.val+b.val)+2*t.val))%4, Nat.mod_lt _ (by decide)⟩
private def tagAt (t : F) (k : Fin 4) (j : Nat) : F :=
  ⟨(triples >>> (12*(4*t.val+k.val)+4*j))%16,Nat.mod_lt _ (by decide)⟩
private theorem selected_triple : ∀ a b : F, 0 < (sole a b).val ∧ ∀ t : F,
    t≠0 → t ≠ sole a b → ∀ j : Fin 3,
    let f := tagAt t (pick a b t) j.val
    0<f.val ∧ charBit f t=true ∧ f≠a ∧ f≠b := by decide
private theorem inverse_columns : ∀ (t : F) (k : Fin 4) (j : Fin 32),
    (inverseColumn (tagAt t k 0) j ^^^ inverseColumn (tagAt t k 1) j) =
      inverseColumn (tagAt t k 2) j := by decide
private theorem zero_triple (t : F) (k : Fin 4) :
    qAdd (invForm (tagAt t k 0)) (invForm (tagAt t k 1)) = invForm (tagAt t k 2) := by
  funext i j
  have h := congrArg (fun n : Nat => n.testBit i.val) (inverse_columns t k j)
  simp only [Nat.testBit_xor] at h
  change bxor ((inverseColumn (tagAt t k 0) j).testBit i.val)
      ((inverseColumn (tagAt t k 1) j).testBit i.val) = _
  calc
    _ = (((inverseColumn (tagAt t k 0) j).testBit i.val) ^^ ((inverseColumn (tagAt t k 1) j).testBit i.val)) := by
      cases (inverseColumn (tagAt t k 0) j).testBit i.val <;> cases (inverseColumn (tagAt t k 1) j).testBit i.val <;> rfl
    _ = _ := h

def size (vertices : List (List F)) (f : F) :=
  sumList (fun xs : List F => b2n (xs.any (charBit f))) vertices
def degreeAtLeast (n : Nat) (vertices : List (List F)) :=
  sumList (fun xs : List F => if n ≤ xs.length then 1 else 0) vertices
private def orth (t f : F) : Bool := decide (0 < f.val) && !(charBit f t)
private def restricted (t : F) (s : F→Nat) := sumList (fun f => if orth t f then s f else 0) (finList 16)
private theorem cardinal : ∀ t : F, 0<t.val → restricted t (fun _=>1) = 7 := by decide
private theorem lower : ∀ t : F, 0<t.val → restricted t (fun _=>32) = 224 := by decide
private theorem two : ∀ t : F, 0<t.val → ∀ a b : F,
    restricted t (fun f => b2n (charBit f a || charBit f b)) ≤ 6 := by decide
private theorem single_zero : ∀ t : F, restricted t (fun f => b2n (charBit f 0)) = 0 := by decide
private theorem single_self : ∀ t : F, restricted t (fun f => b2n (charBit f t)) = 0 := by decide

private theorem restricted_add (t : F) (u v : F→Nat) :
    restricted t (fun f=>u f+v f) = restricted t u+restricted t v := by
  unfold restricted
  rw [← sumList_add]
  congr 1
  funext f
  cases orth t f <;> rfl

private theorem local_bound (t : F) (ht : 0<t.val) (xs : List F)
    (hleaf : ∀ l : F, xs=[l] → l=0 ∨ l=t) :
    restricted t (fun f => b2n (xs.any (charBit f))) ≤
      6*(if 2≤xs.length then 1 else 0)+(if 3≤xs.length then 1 else 0) := by
  cases xs with
  | nil =>
    have hz : ∀ t : F, restricted t (fun _=>0)=0 := by decide
    exact Nat.le_of_eq (hz t)
  | cons a xs =>
    cases xs with
    | nil =>
      rcases hleaf a rfl with ha|ha <;> subst a
      · simpa [List.any_cons,b2n] using (Nat.le_of_eq (single_zero t))
      · simpa [List.any_cons,b2n] using (Nat.le_of_eq (single_self t))
    | cons b xs =>
      cases xs with
      | nil =>
        simpa [List.any_cons] using two t ht a b
      | cons d rest =>
        have hw := cardinal t ht
        have h : restricted t (fun f => b2n ((a::b::d::rest).any (charBit f))) ≤ restricted t (fun _=>1) := by
          apply sumList_le
          intro f _
          cases orth t f <;> simp [b2n] <;> split <;> omega
        have hs : 2≤(a::b::d::rest).length := by simp
        have hh : 3≤(a::b::d::rest).length := by simp
        rw [if_pos hs,if_pos hh]
        omega

private theorem aggregate (t : F) (ht : 0<t.val) (vertices : List (List F))
    (hleaf : ∀ l : F, [l] ∈ vertices → l=0 ∨ l=t) :
    restricted t (size vertices) ≤ 6*degreeAtLeast 2 vertices + degreeAtLeast 3 vertices := by
  induction vertices with
  | nil =>
    have h : ∀ t : F, restricted t (fun _=>0)=0 := by decide
    exact Nat.le_of_eq (h t)
  | cons xs rest ih =>
    have hw := local_bound t ht xs (fun l e => hleaf l (by simp [e]))
    have hr := ih (fun l h => hleaf l (List.Mem.tail _ h))
    change restricted t (fun f => b2n (xs.any (charBit f)) + size rest f) ≤ _
    rw [restricted_add]
    change _ ≤ 6*((if 2≤xs.length then 1 else 0)+degreeAtLeast 2 rest) +
        ((if 3≤xs.length then 1 else 0)+degreeAtLeast 3 rest)
    omega

/-- With at most two exceptional active supports, every nonzero leaf tag is
the same. On the seven orthogonal characters at least 224 incidences are
needed. A nonleaf of degree two contributes at most six, and all others at
most seven. -/
theorem seven_lower (vertices : List (List F))
    (hpos : ∀ f:F, 0<f.val → 32≤size vertices f)
    (total : sumList (size vertices) (finList 16) ≤ 482)
    (hit : ∀ l:F, [l]∈vertices → ∃ (u v : LinVec), ∀ f:F,
      0<f.val → charBit f l=true → size vertices f=32 →
      pairing v (applyForm (invForm f) u) = true) :
    224 ≤ 6*degreeAtLeast 2 vertices + degreeAtLeast 3 vertices := by
  let bad := (finList 16).filter (fun f => decide (32<size vertices f))
  have hh := InverseTripleSurplus.active_budget (size vertices) hpos
  change 480+bad.length ≤ _ at hh
  have hlen : bad.length≤2 := by omega
  have pad (xs : List F) (hx : xs.length≤2) : ∃ a b:F, ∀ x∈xs, x=a ∨ x=b := by
    rcases xs with _|⟨a,xs⟩
    · exact ⟨0,0,by simp⟩
    rcases xs with _|⟨b,xs⟩
    · exact ⟨a,0,by simp⟩
    cases xs with
    | nil => exact ⟨a,b,by simp⟩
    | cons _ _ => simp at hx
  obtain ⟨a,b,hs⟩ := pad bad hlen
  let t := sole a b
  obtain ⟨ht,htr⟩ := selected_triple a b
  have leaves (l : F) (hl : [l]∈vertices) : l=0 ∨ l=t := by
    by_cases h0 : l=0
    · exact Or.inl h0
    apply Or.inr
    apply Classical.byContradiction
    intro hne
    obtain ⟨u,v,hhit⟩ := hit l hl
    have good (j : Fin 3) :=
      htr l h0 hne j
    have eval (j : Fin 3) : pairing v (applyForm (invForm (tagAt l (pick a b l) j.val)) u) = true := by
      let f := tagAt l (pick a b l) j.val
      obtain ⟨hf, hfl, hfa, hfb⟩ := good j
      apply hhit f hf hfl
      have h₁ := hpos f hf
      apply Classical.byContradiction
      intro hx
      have hbad : f∈bad := List.mem_filter.mpr ⟨mem_finList f, decide_eq_true (show 32<size vertices f by omega)⟩
      exact (hs f hbad).elim hfa hfb
    exact triple_contradiction _ _ _ u v (zero_triple l (pick a b l)) (eval 0) (eval 1) (eval 2)
  have hcount := aggregate t ht vertices leaves
  have hlow : restricted t (fun _=>32) ≤ restricted t (size vertices) := by
    apply sumList_le
    intro f _
    by_cases h : orth t f = true
    · have hpair : 0<f.val ∧ charBit f t=false := by simpa [orth] using h
      have hp := hpair.1
      simp [h, hpos f hp]
    · simp [h]
  rw [lower t ht] at hlow
  omega

/-- The projected escape row D=43, P=40, c=2 has at most 33 nonleaves
and at most 18 vertices of degree at least three. -/
theorem exclude_exception (vertices : List (List F))
    (hpos : ∀ f:F, 0<f.val → 32≤size vertices f)
    (total : sumList (size vertices) (finList 16) ≤ 482)
    (hit : ∀ l:F, [l]∈vertices → ∃ (u v : LinVec), ∀ f:F,
      0<f.val → charBit f l=true → size vertices f=32 →
      pairing v (applyForm (invForm f) u) = true)
    (nonleaf : degreeAtLeast 2 vertices ≤ 33) (high : degreeAtLeast 3 vertices ≤ 18) : False := by
  have h := seven_lower vertices hpos total hit
  omega
end Matmul4x4.Proofs.SevenCharacters
