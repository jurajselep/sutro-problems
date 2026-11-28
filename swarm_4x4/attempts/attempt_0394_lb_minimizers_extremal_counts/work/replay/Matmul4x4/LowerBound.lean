import Matmul4x4.Proofs.BackwardQuadraticReads
import Matmul4x4.Proofs.SharedCharacterCharge
import Matmul4x4.Proofs.FiveFamilyGraph
import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalFrontierCuts
import Matmul4x4.Proofs.RelayElimination
import Matmul4x4.Proofs.CoefficientOrigins

namespace Matmul4x4.LowerBound
open Classical Matmul4x4.Spec Matmul4x4.Proofs

def bestLBScore : Nat := 448

/-- Each physical multiplication fixes both operand directions and a single four-bit
output coefficient. No feasible endpoint family can realize all fifteen characters
at weighted read cost below 448. -/
theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore := by
  unfold bestLBScore
  by_cases small : p.cost ≤ 447
  · obtain ⟨rs,ks,c,nd,he,cover,used,hc,family⟩ := FiveFamilyGraph.program_graph p hv small
    obtain ⟨total,frequent,visibility,failures,tight,leaves⟩ :=
      ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc
    have masks := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
    dsimp only at masks
    rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at masks
    apply False.elim
    apply FiveFamilyCuts.impossible _ _ _ _ _ _ _ _ _ family
    refine ⟨total, frequent, visibility, failures, fun eq => (tight eq).2, leaves,
      masks.1, masks.2.1, ?_⟩
    intro four empty zero
    rcases masks.2.2 four with a | b
    · apply Or.inl
      rw [empty,Nat.mul_zero] at failures
      omega
    · exact Or.inr (b zero empty)
  · omega

/-- The physical relay read is paid above the certified optimum floor whenever
    its multiplication can write directly to the relay destination. -/
theorem lower_bound_with_bypassable_relay (p : Program) (hv : ValidMatmul4x4 p)
    (pre mid post : List Inst) (scratch dst a b : Nat)
    (hp : p.ops = pre ++ [.mul scratch a b] ++ mid ++ [.copy dst scratch] ++ post)
    (hw : RelayElimination.untouched mid scratch dst)
    (hd : scratch ∉ CutwidthM1.liveAt post p.outputs) :
    p.cost ≥ bestLBScore + addrCost scratch := by
  obtain ⟨q,hq,hsave⟩ := RelayElimination.bypass_relay p hv pre mid post scratch dst a b hp hw hd
  rw [← hsave]
  exact Nat.add_le_add_right (matmul_4x4_lower_bound q hq) _

/-- Delaying the original multiplication can also remove the relay read
    when the relay destination is busy but both operands are still available. -/
theorem lower_bound_with_delayable_relay (p : Program) (hv : ValidMatmul4x4 p)
    (pre mid post : List Inst) (scratch dst a b : Nat)
    (hp : p.ops = pre ++ [.mul scratch a b] ++ mid ++ [.copy dst scratch] ++ post)
    (hread : scratch ∉ CutwidthM1.allSrcs mid)
    (hsw : scratch ∉ mid.map TierDecomp.instDst)
    (haw : a ∉ mid.map TierDecomp.instDst) (hbw : b ∉ mid.map TierDecomp.instDst)
    (hd : scratch ∉ CutwidthM1.liveAt post p.outputs) :
    p.cost ≥ bestLBScore + addrCost scratch := by
  obtain ⟨q,hq,hsave⟩ :=
    RelayElimination.delay_to_relay p hv pre mid post scratch dst a b hp hread hsw haw hbw hd
  rw [← hsave]
  exact Nat.add_le_add_right (matmul_4x4_lower_bound q hq) _

/-- An unread producing operation can be omitted, including when its
    coefficient is independently produced again after the overwrite. -/
theorem lower_bound_with_unread_birth (p : Program) (hv : ValidMatmul4x4 p)
    (pre post : List Inst) (scratch a b : Nat)
    (hp : p.ops = pre ++ .mul scratch a b :: post)
    (hd : scratch ∉ CutwidthM1.liveAt post p.outputs) :
    p.cost ≥ bestLBScore + addrCost a + addrCost b := by
  obtain ⟨q,hq,hsave⟩ := RelayElimination.remove_unread_write p hv pre post (.mul scratch a b) hp hd
  rw [← hsave]
  simp only [instReadCost, Nat.add_assoc]
  exact Nat.add_le_add_right (matmul_4x4_lower_bound q hq) _

/-- At the minimum cap, a sole relay whose scratch address survives the
    window needs both an occupied relay destination and a killed operand. -/
theorem minimum_relay_dependencies (p : Program) (hv : ValidMatmul4x4 p)
    (hcost : p.cost ≤ bestLBScore) (pre mid post : List Inst) (scratch dst a b : Nat)
    (hp : p.ops = pre ++ [.mul scratch a b] ++ mid ++ [.copy dst scratch] ++ post)
    (hread : ∀ i ∈ mid, scratch ∉ TierDecomp.instSrcs i)
    (hwrite : scratch ∉ mid.map TierDecomp.instDst)
    (hdead : scratch ∉ CutwidthM1.liveAt post p.outputs) :
    (∃ i ∈ mid, dst ∈ TierDecomp.instSrcs i ∨ dst = TierDecomp.instDst i) ∧
      (a ∈ mid.map TierDecomp.instDst ∨ b ∈ mid.map TierDecomp.instDst) := by
  have hpay := TierDecomp.ceilSqrtAux_ge_self scratch scratch 1
  change 1 ≤ addrCost scratch at hpay
  constructor
  · apply Classical.byContradiction
    intro h
    have hw : RelayElimination.untouched mid scratch dst := by
      intro i hi
      have hnot : ¬ (dst ∈ TierDecomp.instSrcs i ∨ dst = TierDecomp.instDst i) :=
        fun hd => h ⟨i, hi, hd⟩
      exact ⟨hread i hi, fun hr => hnot (.inl hr),
        fun he => hwrite (he ▸ List.mem_map_of_mem hi), fun he => hnot (.inr he)⟩
    have hc := lower_bound_with_bypassable_relay p hv pre mid post scratch dst a b hp hw hdead
    omega
  · apply Classical.byContradiction
    intro h
    have aux (xs : List Inst) (hr : ∀ i ∈ xs, scratch ∉ TierDecomp.instSrcs i) :
        scratch ∉ CutwidthM1.allSrcs xs := by
      induction xs with
      | nil => simp [CutwidthM1.allSrcs]
      | cons i rest ih =>
        simp only [CutwidthM1.allSrcs, List.mem_append, not_or]
        exact ⟨hr i (by simp), ih (fun j hj => hr j (List.mem_cons_of_mem i hj))⟩
    have hc := lower_bound_with_delayable_relay p hv pre mid post scratch dst a b hp (aux mid hread) hwrite
      (fun ha => h (.inl ha)) (fun hb => h (.inr hb)) hdead
    omega

/-- An overwritten original multiplication cannot disappear unread at the
    minimum cap, even when its output coefficient is supplied by fresh work. -/
theorem minimum_birth_read_before_overwrite (p : Program) (hv : ValidMatmul4x4 p)
    (hcost : p.cost ≤ bestLBScore) (pre post : List Inst) (scratch a b : Nat)
    (hp : p.ops = pre ++ .mul scratch a b :: post)
    (hs : scratch ∈ post.map TierDecomp.instDst) :
    scratch ∈ CutwidthM1.readBeforeWrite post := by
  apply Classical.byContradiction
  intro h
  have hd : scratch ∉ CutwidthM1.liveAt post p.outputs := by
    intro hm
    rcases List.mem_append.mp hm with hr | he
    · exact h hr
    · exact (of_decide_eq_true (List.mem_filter.mp he).2) hs
  have hc := lower_bound_with_unread_birth p hv pre post scratch a b hp hd
  have ha := TierDecomp.ceilSqrtAux_ge_self a a 1
  change 1 ≤ addrCost a at ha
  omega

end Matmul4x4.LowerBound
