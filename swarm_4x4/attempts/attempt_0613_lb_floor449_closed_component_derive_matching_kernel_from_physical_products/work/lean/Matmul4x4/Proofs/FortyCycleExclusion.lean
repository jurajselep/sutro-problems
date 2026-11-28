import Matmul4x4.Proofs.FortyDirections
import Matmul4x4.Proofs.PhysicalColumnParity

namespace Matmul4x4.Proofs.FortyCycleExclusion
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency GlobalEndpointBudget
open EndpointStarBudget MatchingEndpoints FourMaskSound ClosedPairClass

private theorem pack_inj {u v : Label} (h : entryKey u.1 u.2=entryKey v.1 v.2) : u=v := by
  unfold entryKey at h
  have b := u.2.isLt
  have d := v.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem reverse_ok (a b : Label) : pairOK 65534 a.1 a.2 b.1 b.2 =
    pairOK 65534 b.1 b.2 a.1 a.2 := by simp only [pairOK,Nat.or_comm (vmask a.1),Nat.xor_comm (mmask (a.1,a.2))]

private theorem pair_word (a b : Label)
    (bits : ∀ f : Fin 16, 0<f.val → parity [a,b] (bit f) = [a,b].any (visible f)) :
    pairOK 65534 a.1 a.2 b.1 b.2=true := by
  apply pair_ok
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
  by_cases hi : i<16
  · let f : Fin 16 := ⟨i,hi⟩
    by_cases hz : i=0
    · subst i; simp
    · change (((support [a,b]).testBit f.val ^^ (matchWord [a,b]).testBit f.val) && _) = false
      rw [support_at,match_at,bits f (Nat.pos_of_ne_zero hz)]
      simp
  · have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 65534<2^16) h),Bool.and_false]

private theorem common (a b c : Label) (ab : pairOK 65534 a.1 a.2 b.1 b.2=true)
    (ac : pairOK 65534 a.1 a.2 c.1 c.2=true) (a0 : a.1.val≠0) (b0 : b.1.val≠0)
    (c0 : c.1.val≠0) (ne : a.1≠b.1) (nc : a.1≠c.1) : b=c := by
  have first := unique_partner a.1 a.2 b.1 b.2 a0 b0 ne ab
  have other := unique_partner a.1 a.2 c.1 c.2 a0 c0 nc ac
  exact pack_inj (first.symm.trans other)

variable [DecidableEq LinVec]
private theorem ends_mem (rs : List Row) (r : Row) (hr : r∈rs) :
    label r∈ends rs r.u ∧ label r∈ends rs r.v := by
  exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp⟩,rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp⟩,rfl⟩)⟩

/-- The physical product list cannot have both forty rows and a
forty-element operand cover. The null vector is the indicator of one
unordered pair of edge labels, restricted to a common selecting character. -/
theorem physical (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (forms : ∀ f,selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (nr : rs.length=40) (nk : ks.length=40) : False := by
  obtain ⟨sat,pairs⟩ := FortyDirections.shape rs ks nd forms cover nr nk
  have split (x) (hx : x∈ks) (a : Label) (ha : a∈ends rs x) :
      ∃ b : Label, (ends rs x=[a,b] ∨ ends rs x=[b,a]) ∧
        a.1.val≠0 ∧ b.1.val≠0 ∧ a.1≠b.1 ∧ pairOK 65534 a.1 a.2 b.1 b.2=true := by
    obtain ⟨u,v,eq,u0,v0,ne⟩ := pairs x hx
    have ok := pair_word u v (fun f hf => eq ▸ local_match rs ks nd cover forms f hf (sat f hf) x hx)
    rw [eq] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨v,Or.inl eq,u0,v0,ne,ok⟩
    · exact ⟨u,Or.inr eq,v0,u0,Ne.symm ne,(reverse_ok u a) ▸ ok⟩
  have same (x y) (hx : x∈ks) (hy : y∈ks) (a : Label) (ax : a∈ends rs x) (ay : a∈ends rs y) :
      ends rs x=ends rs y ∨ ends rs x=(ends rs y).reverse := by
    obtain ⟨b,xb,a0,b0,ne,ab⟩ := split x hx a ax
    obtain ⟨c,yc,_,c0,nc,ac⟩ := split y hy a ay
    have bc := common a b c ab ac a0 b0 c0 ne nc
    subst c
    rcases xb with xb|xb <;> rcases yc with yc|yc <;> simp [xb,yc]
  obtain ⟨root,hr⟩ := List.exists_mem_of_ne_nil (l:=ks) (by intro e; simp [e] at nk)
  obtain ⟨a,b,roots,a0,b0,ne⟩ := pairs root hr
  obtain ⟨f,hf,fa,fb⟩ := joint_selector a.1 b.1 a0 b0 ne
  let as := active rs f ks
  have filter : as=ks.filter (fun x => (tags rs x).any (charBit f)) := active_filter ks _ nd f
  have subset : ∀ (x : LinVec), x∈as → x∈ks := fun x h => (List.mem_filter.mp (filter ▸ h)).1
  have rootmem : root∈as := by
    rw [filter]
    apply List.mem_filter.mpr
    refine ⟨hr,?_⟩
    rw [←tags_eq,roots]
    simp [fa]
  let classOf := fun x => decide (a∈ends rs x)
  let w := fun i : Fin as.length => classOf (as.get i)
  let pivot := index as root rootmem
  have pivot_yes : w pivot=true := by
    have eq : as.get pivot=root := List.getElem_idxOf pivot.isLt
    change decide (a∈ends rs (as.get pivot))=true
    rw [eq,roots]; simp
  apply no_even_class rs ks cover forms f hf (sat f hf) w pivot pivot_yes
  · intro j k adj
    obtain ⟨r,hr,_,orient⟩ := selected_product_witness as f rs k j (active_cover rs f ks cover) adj
    have endsm := ends_mem rs r hr
    obtain ⟨ru,rv⟩ := cover r hr
    have eq := same r.u r.v ru rv (label r) endsm.1 endsm.2
    have e : classOf r.u=classOf r.v := by rcases eq with eq|eq <;> simp [classOf,eq]
    rcases orient with ⟨hu,hv⟩|⟨hu,hv⟩
    · change classOf (as.get k)=classOf (as.get j)
      rwa [←hu,←hv]
    · change classOf (as.get k)=classOf (as.get j)
      rw [←hv,←hu]; exact e.symm
  · intro j yes
    let x := as.get j
    have hx : x ∈ as := List.get_mem _ _
    have and : a∈ends rs x := of_decide_eq_true yes
    have ar : a∈ends rs root := by simp [roots]
    have eq := same x root (subset _ hx) hr a and ar
    have hn : as.Nodup := filter ▸ List.filter_sublist.nodup nd
    have ix : index as x hx=j := Fin.ext (hn.idxOf_getElem j j.isLt)
    have col := PhysicalColumnParity.column as (sat f hf) rs f (active_cover rs f ks cover) x hx
    rw [ix] at col
    rw [col]
    rcases eq with h|h <;> rw [h,roots] <;> simp [visible,fa,fb,bxor_false,bxor_self]

/-- Program-level exclusion for its own exact essential products and operand directions. -/
theorem program (p : Program) (hv : ValidMatmul4x4 p) :
    let ws := FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ¬ (ws.length=40 ∧ SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd=40) := by
  classical
  dsimp only
  obtain ⟨_,_,_,m,n,run,col⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p run col)
  obtain ⟨ks,nd,len,cover,_⟩ := SaturatedLeafRows.exact_cover rs Row.u Row.v
  intro ⟨prod,vertices⟩
  rw [←hp,List.length_map] at prod
  rw [←hp,SaturatedLeafRows.distinct_map_pairs,←len] at vertices
  exact physical rs ks nd he cover prod vertices

/-- The bound holds for every operand cover of any physical wedge
decomposition spanning the sixteen required output forms. -/
theorem cover_bound (ws : List (LinVec × LinVec)) (cc : List LinVec)
    (hs : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hc : ∀ w∈ws, w.1∈cc ∧ w.2∈cc) : 121 ≤ cc.length+2*ws.length := by
  classical
  obtain ⟨rs,hp,he⟩ := expansion_exists ws hs
  obtain ⟨ks,nd,len,cover,_⟩ := SaturatedLeafRows.exact_cover rs Row.u Row.v
  have cover_le := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd cc hc
  rw [←hp,SaturatedLeafRows.distinct_map_pairs,←len] at cover_le
  rw [←hp,List.length_map]
  apply Classical.byContradiction
  intro low
  obtain ⟨nr,nk,_,_⟩ := FortyDirections.tight rs ks nd he cover (by omega)
  exact physical rs ks nd he cover nr nk

/-- Across every valid program, the number of distinct operand directions
plus twice the number of exact essential products is at least 121. -/
theorem incidence (p : Program) (hv : ValidMatmul4x4 p) :
    let ws := FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    121 ≤ SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd + 2*ws.length := by
  classical
  intro ws
  obtain ⟨_,_,_,m,n,run,col⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨ks,_,len,cover,_⟩ := SaturatedLeafRows.exact_cover ws Prod.fst Prod.snd
  rw [←len]
  exact cover_bound ws ks (ExactProducts.spans_outputs p run col) cover

#print axioms cover_bound
#print axioms incidence
#print axioms program
end Matmul4x4.Proofs.FortyCycleExclusion
