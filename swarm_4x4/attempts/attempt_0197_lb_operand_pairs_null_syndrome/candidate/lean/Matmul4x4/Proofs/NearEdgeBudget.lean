import Matmul4x4.Proofs.NullSyndrome
import Matmul4x4.Proofs.GlobalEndpointBudget
namespace Matmul4x4.Proofs.NearEdgeBudget
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf SharedImageLeaf
open ConnectedLeafBudget TaggedAdjacency PhysicalCharacterBudget
private theorem join {V} {es : List (V×V)} {a b c : V} (ab : Reach es a b) (bc : Reach es b c) :
    Reach es a c := by
  induction bc with
  | here => exact ab
  | step _ e ih => exact ih.step e
private theorem back {V} {es : List (V×V)} {a b : V} (ab : Reach es a b) : Reach es b a := by
  induction ab with
  | here => exact .here
  | step _ e ih => exact join (Reach.here.step e.symm) ih
private theorem parts {V} (vs : List V) (keep : V → Bool) :
    (vs.filter keep).length + (vs.filter fun v => !(keep v)).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons a vs ih => cases h : keep a <;> simp [h] <;> omega
private theorem endpoint_count {V} (es : List (V×V)) :
    (es.flatMap fun e => [e.1,e.2]).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons a es ih => simp [ih]; omega

/-- An occupied ambient graph whose root component contains two disjoint copies of
the failed list, one leaf and its distinct neighbour, must spend the extra edges. -/
theorem packed_component {V : Type} [DecidableEq V] (vs : List V) (es : List (V×V))
    (nd : vs.Nodup) (occ : ∀ v∈vs, ∃ e∈es, v=e.1 ∨ v=e.2)
    (root : V) (packed : List V) (ndp : packed.Nodup)
    (hp : ∀ v∈packed, v∈vs ∧ Reach es root v) :
    vs.length+packed.length ≤ 2*es.length+2 := by
  classical
  let keep := fun v => decide (Reach es root v)
  let take := fun e : V×V => keep e.1
  let comp := vs.filter keep
  let sub := es.filter take
  have adjacent (e : V×V) (he : e∈es) : Reach es root e.1 ↔ Reach es root e.2 :=
    ⟨fun h => h.step (Or.inl he),fun h => h.step (Or.inr he)⟩
  have inner (v : V) (hr : Reach es root v) : Reach sub root v := by
    induction hr with
    | here => exact .here
    | @step a b ha adj ih =>
      rcases adj with e|e
      · exact ih.step (Or.inl (List.mem_filter.mpr ⟨e,by simpa [take,keep] using ha⟩))
      · exact ih.step (Or.inr (List.mem_filter.mpr ⟨e,by simpa [take,keep] using ha.step (Or.inr e)⟩))
  have interior : comp.length≤sub.length+1 := by
    apply edge_floor _ _ (List.filter_sublist.nodup nd) (connected_of_reach _ _ ?_)
    intro a ha b hb
    exact join (back (inner a (of_decide_eq_true (List.mem_filter.mp ha).2)))
      (inner b (of_decide_eq_true (List.mem_filter.mp hb).2))
  have packing : packed.length≤comp.length := ndp.length_le_of_subset (fun v hv =>
    List.mem_filter.mpr ⟨(hp v hv).1,decide_eq_true (hp v hv).2⟩)
  let outside := vs.filter fun v => !(keep v)
  let rest := es.filter fun e => !(take e)
  have outer : outside.length≤2*rest.length := by
    rw [← endpoint_count]
    apply (List.filter_sublist.nodup nd).length_le_of_subset
    intro v hv
    obtain ⟨hmem,hn⟩ := List.mem_filter.mp hv
    obtain ⟨e,he,hend⟩ := occ v hmem
    have no : ¬Reach es root v := by simpa [keep] using hn
    have noleft : ¬Reach es root e.1 := by
      rcases hend with h|h
      · simpa only [h] using no
      · exact fun ok => no (h ▸ (adjacent e he).mp ok)
    refine List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨he,by simpa [take,keep] using noleft⟩,?_⟩
    rcases hend with h|h <;> simp [h]
  have vc : comp.length+outside.length=vs.length := parts vs keep
  have ec : sub.length+rest.length=es.length := parts es take
  omega

private theorem parity_filtered {V} (vs : List V) (w p : V→Bool) :
    parityOn w (vs.filter p) = parity vs (fun v => p v && w v) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    cases h : p a with
    | false => simp [h,ih,false_bxor]
    | true =>
      simp only [List.filter,h,parityOn,parity_cons,Bool.true_and,ih]
      cases w a <;> cases parity vs (fun v => p v && w v) <;> rfl

/-- At n=33 every failed leaf requires one additional selected raw product
above the sixteen required to span the output character. -/
theorem near_budget (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (hs : ∀ i j,M i j=M j i) (hd : ∀ i,M i i=false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (es : List (Fin 33 × Fin 33))
    (occ : ∀ v : Fin 33, ∃ e∈es, v=e.1 ∨ v=e.2)
    (hedge : ∀ i j, M i j=true → (i,j)∈es ∨ (j,i)∈es)
    (failed : List (Fin 33)) (nd : failed.Nodup)
    (leaves : ∀ i∈failed, ∃ j, (∀ k,M i k=(j==k)) ∧
      pairing (fun q => X q j) (applyForm inv (fun q => X q i))=false) :
    16+failed.length≤es.length := by
  classical
  obtain ⟨w,p,wp,null,unique⟩ := NullConfinement.one_null M X inv hs hd right
  let ns := fun a => (finList 33).filter fun j => M j a
  have eq (y : Cube 33) (a : Fin 33) : parityOn y (ns a)=act (transpose M) y a := parity_filtered _ _ _
  have reach (v : Fin 33) (h : w v=true) : Reach es p v :=
    root_reaches_support es ns (fun a b hb => (hedge b a (List.mem_filter.mp hb).2).symm) p w wp
      (fun a => (eq w a).trans (congrFun null a))
      (fun y hz => unique y (funext fun a => (eq y a).symm.trans (hz a))) v h
  let mate := fun i => if hi : i∈failed then (leaves i hi).choose else i
  have mprop (i : Fin 33) (hi : i∈failed) : (∀ k,M i k=(mate i==k)) ∧
      pairing (fun q => X q (mate i)) (applyForm inv (fun q => X q i))=false := by
    simpa [mate,hi] using (leaves i hi).choose_spec
  have on (i : Fin 33) (hi : i∈failed) : w i=true := by
    cases h : w i
    · have pos := leaf_of_zero_kernel_bit M X inv w p i (mate i) wp null right (mprop i hi).1 h
      rw [(mprop i hi).2] at pos
      contradiction
    · rfl
  have off (i : Fin 33) (hi : i∈failed) : w (mate i)=false := by
    have row := congrFun null i
    have h : transpose M=M := funext fun a => funext fun b => hs b a
    rw [h] at row
    have loc := NullSyndrome.row_at M (mate i) i (mprop i hi).1 w
    exact loc.symm.trans row
  have inject : (failed.map mate).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun hi hj ne hm =>
    ne (NullSyndrome.siblings M X inv w p wp null right _ _ _
      (mprop _ hi).1 (fun k => (mprop _ hj).1 k |>.trans (by rw [hm])) (mprop _ hi).2 (by rw [hm]; exact (mprop _ hj).2))) nd)
  have both := List.nodup_append.mpr (show failed.Nodup ∧ (failed.map mate).Nodup ∧
      ∀ a∈failed,∀ b∈failed.map mate,a≠b from ⟨nd,inject,by
        rintro a ha b hb rfl
        obtain ⟨i,hi,e⟩ := List.mem_map.mp hb
        have hn := off i hi
        rw [e,on _ ha] at hn
        contradiction⟩)
  have count := packed_component (finList 33) es (by decide) (fun v _ => occ v) p _ both (by
    intro v hv
    refine ⟨mem_finList _,?_⟩
    rcases List.mem_append.mp hv with hf|hm
    · exact reach v (on v hf)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      exact (reach i (on i hi)).step (hedge i (mate i) (by rw [(mprop i hi).1]; simp)))
  simp only [length_finList,List.length_append,List.length_map] at count
  omega

private theorem near_matrix {n} (len : n=33) (f : Fin 16) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n) (hs : ∀ i j,M i j=M j i) (hd : ∀ i,M i i=false)
    (fac : mul X (mul M (transpose X))=omegaMat4 (f16Mat f))
    (es : List (Fin n × Fin n)) (occ : ∀ v, ∃ e∈es, v=e.1 ∨ v=e.2)
    (hedge : ∀ i j,M i j=true → (i,j)∈es ∨ (j,i)∈es)
    (failed : List (Fin n)) (nd : failed.Nodup)
    (leaf : ∀ i∈failed, ∃ j, (∀ k, M i k=(j==k)) ∧
      pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i))=false) :
    16+failed.length≤es.length := by
  subst n
  apply near_budget M X (invForm f) hs hd _ es occ hedge failed nd leaf
  intro v
  rw [act_mul M (transpose X),act_mul X,fac]
  change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v)=v
  rw [← form_eq]
  exact apply_inverse f hf v

variable [DecidableEq LinVec]
private theorem raw_count (rs : List Row) (f : Fin 16) (ks : List LinVec)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks) :
    (rawEdges ks f rs).length=rs.countP (fun r => charBit f r.tag) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun s hs => cover s (.tail _ hs))
    cases hr : charBit f r.tag with
    | false => simpa [rawEdges,rawEdge,hr] using tail
    | true =>
      obtain ⟨hu,hv⟩ := cover r (.head _) hr
      simpa [rawEdges,rawEdge,hr,hu,hv] using congrArg Nat.succ tail

theorem on_actual_rows (ks : List LinVec) (ndk : ks.Nodup) (rs : List Row)
    (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks) (f : Fin 16) (hf : 0<f.val)
    (he : selected f rs=omegaMat4 (f16Mat f)) (hn : (active rs f ks).length=33)
    (failed : List (Fin (active rs f ks).length)) (nd : failed.Nodup)
    (miss : ∀ i∈failed, MissedLeaf (active rs f ks) f rs i) :
    16 + failed.length ≤ rs.countP (fun r => charBit f r.tag) := by
  let as := active rs f ks
  have cover := active_cover rs f ks hk
  have filt : as=ks.filter (fun x => (GlobalEndpointBudget.tags rs x).any (charBit f)) :=
    GlobalEndpointBudget.active_filter ks (occurrences rs) ndk f
  have nda : as.Nodup := filt ▸ List.filter_sublist.nodup ndk
  rw [← raw_count rs f as cover]
  refine near_matrix hn f hf (adjacency as f rs) (directions as) (symmetric as f rs)
    (diagonal_zero as f rs) ((factorization rs f as cover).trans he) (rawEdges as f rs) ?_
    (raw_edge_support as f rs cover) failed nd ?_
  · intro v
    let x := as.get v
    have hx : x∈as := List.get_mem _ _
    have active_x := (List.mem_filter.mp (filt ▸ hx)).2
    obtain ⟨t,ht,lit⟩ := List.any_eq_true.mp active_x
    obtain ⟨o,ho,et⟩ := List.mem_map.mp ht
    obtain ⟨hm,ox⟩ := List.mem_filter.mp ho
    have same (r : Row) (hr : r∈rs) (hit : charBit f r.tag=true) (ep : r.u=x ∨ r.v=x) :
        ∃ e∈rawEdges as f rs, v=e.1 ∨ v=e.2 := by
      obtain ⟨hu,hv⟩ := cover r hr hit
      change r.u∈as at hu
      change r.v∈as at hv
      refine ⟨(index as r.u hu,index as r.v hv),List.mem_filterMap.mpr
        ⟨r,hr,by simp [rawEdge,hit,hu,hv]⟩,?_⟩
      have idx : ∀ y (hy : y∈as), y=x → v=index as y hy := by
        intro y hy h
        subst y
        apply Fin.ext
        exact (nda.idxOf_getElem v.val v.isLt).symm
      exact ep.imp (idx r.u hu) (idx r.v hv)
    have ox' : o.1=x := beq_iff_eq.mp ox
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      change r.tag=t at et
      exact same r hr (by rwa [et]) (Or.inl ox')
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      change r.tag=t at et
      exact same r hr (by rwa [et]) (Or.inr ox')
  · intro i hi
    obtain ⟨pre,r,post,x,y,hx,eq,rfl,hne,lit,ori,alone,hm⟩ := miss i hi
    have m : r∈rs := eq ▸ List.mem_append_right _ (List.Mem.head _)
    obtain ⟨hu,hv⟩ := cover r m lit
    have hy : y∈as := by rcases ori with ⟨_,e⟩|⟨e,_⟩; exact e ▸ hv; exact e ▸ hu
    refine ⟨index as y hy,?_,?_⟩
    · change ∀ k, adjacency as f rs (index as x hx) k=_
      have hrow := physical_leaf_row as f pre r post x y hx hy hne lit ori alone
      exact eq ▸ hrow
    · rw [direction_index,direction_index,hm]

theorem program_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec), ks.Nodup → (∀ r∈rs,r.u∈ks ∧ r.v∈ks) → ∀ f : Fin 16, 0<f.val →
        (active rs f ks).length=33 → ∀ failed : List (Fin (active rs f ks).length), failed.Nodup →
          (∀ i∈failed, MissedLeaf (active rs f ks) f rs i) →
          16+failed.length ≤ rs.countP (fun r => charBit f r.tag) := by
  obtain ⟨_,_,_,_,_,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks nd hk f hf => on_actual_rows ks nd rs hk f hf (he f)⟩
end Matmul4x4.Proofs.NearEdgeBudget
