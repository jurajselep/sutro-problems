import Matmul4x4.Proofs.WalshEnvelope

namespace Matmul4x4.Proofs.WalshPairedSlots
open Algebra CharacterRows EndpointStarBudget GlobalEndpointBudget TaggedAdjacency
open Pigeonhole WalshEndpointIdentity WalshEnvelope
variable [DecidableEq LinVec]

private theorem count_star (k : LinVec) (t : F) (xs : List (LinVec × F)) :
    (star k (xs.filter (fun o=>o.2==t))).length = (star k xs).count t := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases e : a.1=k <;> by_cases h : a.2=t <;>
      simp [star,e,h,Ne.symm] at ih ⊢ <;> exact ih

theorem paired_counts (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks) (t : F) :
    sumList (fun k => (tags rs k).count t) ks=2*(rs.filter (fun r=>r.tag==t)).length := by
  have both := endpoint_total ks ((occurrences rs).filter (fun a=>a.2==t)) nd (by
    intro o ho
    rcases List.mem_append.mp (List.mem_filter.mp ho).1 with h|h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h; exact (cover r hr).1
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h; exact (cover r hr).2)
  simp only [count_star] at both
  simpa [tags,occurrences,List.filter_append,List.filter_map,Function.comp_def,Nat.two_mul] using both

omit [DecidableEq LinVec] in
private theorem local_zero (t : F) (ts : List F) (deg : ts.length≤2) (jp : joint t ts=0) :
    ts.count t=leaf t ts := by
  rcases ts with _|⟨a,ts⟩
  · rfl
  rcases ts with _|⟨b,ts⟩
  · by_cases h : a=t <;> simp [leaf,b2n,h,Ne.symm]
  rcases ts with _|⟨c,ts⟩
  · by_cases ha : t=a <;> by_cases hb : t=b <;> simp [leaf,joint,b2n,ha,hb,Ne.symm] at jp ⊢
  · simp at deg

theorem zero_joint_even (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks) (t : F)
    (shape : ∀ k∈ks,(tags rs k).length≤2)
    (z : sumList (fun k => joint t (tags rs k)) ks=0) :
    sumList (fun k => leaf t (tags rs k)) ks=2*(rs.filter (fun r=>r.tag==t)).length := by
  have point := point_eq ks (fun _=>0) (fun k=>joint t (tags rs k))
    (fun _ _=>Nat.zero_le _) (by simp [z,sumList_const])
  exact (sum_congr ks _ _ (fun k hk=>(local_zero t _ (shape k hk) (point k hk).symm).symm)).trans
    (paired_counts ks rs nd cover t)

def pairedSlots (mask : Nat) (t : F) :=
  let s := slots mask 0 t
  if 8*s+2*totalH mask=32+4*seen mask t ∧ s%2=1 then s-1 else s

theorem paired_slot (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (mask : Nat)
    (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (shape : ∀ k∈ks,(tags rs k).length≤2)
    (sat : ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f, (active rs f ks).length=base f+2*b2n (high mask f))
    (t : F) (nz : 0<t.val) :
    sumList (fun k => leaf t (tags rs k)) ks ≤ pairedSlots mask t := by
  have hq : sumList (fun k=>quad (tags rs k)) ks=0 := by
    have eq := sum_congr ks (fun k=>quad (tags rs k)) (fun _=>0) (by
      intro k hk
      have d := shape k hk
      have ne : (tags rs k).length≠4 := by omega
      simp [quad,b2n,ne])
    simpa only [sumList_const,Nat.zero_mul] using eq
  have lim := physical_slots ks rs nd mask 0 (fun k hk=>Or.inl (shape k hk)) sat hs hq t nz
  unfold pairedSlots
  dsimp only
  split
  · rename_i tight
    have eq := physical ks rs nd (high mask) (fun _=>0) (fun k hk=>Or.inl (shape k hk)) sat
      (fun f => by simpa only [base,Nat.add_zero] using hs f) t nz
    have off : on t (fun _=>0)=0 := by simp [on,sumList_const]
    simp only [sumList_const,Nat.zero_mul,Nat.add_zero,off,Nat.mul_zero,hq] at eq
    change 8*_ + 4*_+2*totalH mask=32+4*seen mask t at eq
    have parity := zero_joint_even ks rs nd cover t shape
    omega
  · exact lim

end Matmul4x4.Proofs.WalshPairedSlots
