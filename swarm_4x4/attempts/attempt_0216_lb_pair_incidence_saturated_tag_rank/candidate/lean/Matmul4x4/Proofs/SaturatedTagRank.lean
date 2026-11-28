import Matmul4x4.Proofs.SaturatedTagMeaning
import Matmul4x4.Proofs.SaturatedTagPage0
import Matmul4x4.Proofs.SaturatedTagPage1
import Matmul4x4.Proofs.SaturatedTagPage2
import Matmul4x4.Proofs.SaturatedTagPage3
import Matmul4x4.Proofs.SaturatedTagPage4
import Matmul4x4.Proofs.SaturatedTagPage5
import Matmul4x4.Proofs.SaturatedTagPage6
import Matmul4x4.Proofs.SaturatedTagPage7
import Matmul4x4.Proofs.SaturatedTagPage8
import Matmul4x4.Proofs.SaturatedTagPage9
import Matmul4x4.Proofs.SaturatedTagPage10
import Matmul4x4.Proofs.SaturatedTagPage11
import Matmul4x4.Proofs.SaturatedTagPage12
import Matmul4x4.Proofs.SaturatedTagPage13
import Matmul4x4.Proofs.SaturatedTagPage14
import Matmul4x4.Proofs.SaturatedTagPage15

namespace Matmul4x4.Proofs.SaturatedTagRank
open Algebra Pigeonhole AllOutputTags AllPencilTags SaturatedTagData SaturatedTagCheck SaturatedTagMeaning

private theorem checked (t : W) : check t.val=true := by
  let hi : Fin 16 := ⟨t.val/4096, by have := t.isLt; omega⟩
  let mid : Fin 256 := ⟨(t.val%4096)/16,by omega⟩
  let lo : Fin 16 := ⟨t.val%16,by omega⟩
  have eq : t.val=hi.val*4096+mid.val*16+lo.val := by dsimp [hi,mid,lo]; omega
  rw [eq]
  have cases : hi.val=0 ∨ hi.val=1 ∨ hi.val=2 ∨ hi.val=3 ∨ hi.val=4 ∨ hi.val=5 ∨ hi.val=6 ∨ hi.val=7 ∨ hi.val=8 ∨ hi.val=9 ∨ hi.val=10 ∨ hi.val=11 ∨ hi.val=12 ∨ hi.val=13 ∨ hi.val=14 ∨ hi.val=15 := by have := hi.isLt; omega
  rcases cases with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g
  · rw [g]; exact page0 mid lo
  · rw [g]; exact page1 mid lo
  · rw [g]; exact page2 mid lo
  · rw [g]; exact page3 mid lo
  · rw [g]; exact page4 mid lo
  · rw [g]; exact page5 mid lo
  · rw [g]; exact page6 mid lo
  · rw [g]; exact page7 mid lo
  · rw [g]; exact page8 mid lo
  · rw [g]; exact page9 mid lo
  · rw [g]; exact page10 mid lo
  · rw [g]; exact page11 mid lo
  · rw [g]; exact page12 mid lo
  · rw [g]; exact page13 mid lo
  · rw [g]; exact page14 mid lo
  · rw [g]; exact page15 mid lo

/-- A tag outside the outer products has an explicit invertible left
multiplier annihilating all four generators of one field pencil. -/
theorem outer_or_invisible (t : W) :
    t.val=outer (rowMask t.val) (firstRow t.val) ∨
      ∃ S T : Matrix4, (∀ a b, matMul4 S T a b=idMat4 a b) ∧
        (∀ a b, matMul4 T S a b=idMat4 a b) ∧
        ∀ k : Fin 4, dot t.val (leftBasis S k)=false := by
  have test := checked t
  rcases Bool.or_eq_true.mp test with outer_eq | found
  · exact Or.inl (eq_of_beq outer_eq)
  · obtain ⟨bounds,off'⟩ := Bool.and_eq_true.mp found
    obtain ⟨hp,hs⟩ := Bool.and_eq_true.mp bounds
    have pos : 0<witness t.val := of_decide_eq_true hp
    have bound : witness t.val≤55 := of_decide_eq_true hs
    let ix : Fin 55 := ⟨witness t.val-1,by omega⟩
    let e := frame ix.val
    have dark : off t.val e=true := off'
    obtain ⟨left,right,h0,h1,h2,h3⟩ := frames_sound ix
    refine Or.inr ⟨matrix e.s,matrix e.inv,left,right,?_⟩
    have dn : hit t.val e.s=false ∧ hit t.val e.x=false ∧ hit t.val e.y=false ∧ hit t.val e.z=false := by
      simpa [off,and_assoc] using dark
    intro k
    apply fin4_cases (P:=fun k => dot t.val (leftBasis (matrix e.s) k)=false) _ _ _ _ k
    · have eq : leftBasis (matrix e.s) 0 = matrix e.s := funext fun a => funext fun b => h0 a b
      change dot t.val (leftBasis (matrix e.s) 0)=false
      rw [eq,←word_pairing]
      exact dn.1
    · have eq : leftBasis (matrix e.s) 1 = matrix e.x := funext fun a => funext fun b => h1 a b
      change dot t.val (leftBasis (matrix e.s) 1)=false
      rw [eq,←word_pairing]
      exact dn.2.1
    · have eq : leftBasis (matrix e.s) 2 = matrix e.y := funext fun a => funext fun b => h2 a b
      change dot t.val (leftBasis (matrix e.s) 2)=false
      rw [eq,←word_pairing]
      exact dn.2.2.1
    · have eq : leftBasis (matrix e.s) 3 = matrix e.z := funext fun a => funext fun b => h3 a b
      change dot t.val (leftBasis (matrix e.s) 3)=false
      rw [eq,←word_pairing]
      exact dn.2.2.2

theorem always_visible_outer (t : W)
    (hitEvery : ∀ S T : Matrix4, (∀ a b, matMul4 S T a b=idMat4 a b) →
      (∀ a b, matMul4 T S a b=idMat4 a b) → ∃ k : Fin 4, dot t.val (leftBasis S k)=true) :
    t.val=outer (rowMask t.val) (firstRow t.val) := by
  rcases outer_or_invisible t with eq|⟨S,T,lr,rl,off⟩
  · exact eq
  · obtain ⟨k,on⟩ := hitEvery S T lr rl
    rw [off k] at on
    contradiction
end Matmul4x4.Proofs.SaturatedTagRank
