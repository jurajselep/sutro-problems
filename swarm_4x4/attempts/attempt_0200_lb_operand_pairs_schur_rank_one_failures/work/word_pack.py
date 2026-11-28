from pathlib import Path
p=Path(__file__).resolve().parent.parent/'candidate/lean/Matmul4x4/Proofs/SchurWord.lean'
p.write_text('''import Matmul4x4.Proofs.SchurSelection

namespace Matmul4x4.Proofs.SchurWord
open SchurThree SchurRankOne SchurSelection
abbrev Word := Fin 65536
abbrev Row := Fin 16
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

private structure Rows where r0 : Row; r1 : Row; r2 : Row; r3 : Row
private def rows (w : Word) : Rows := ⟨Fin.ofNat 16 w.val,Fin.ofNat 16 (w.val/16),
  Fin.ofNat 16 (w.val/256),Fin.ofNat 16 (w.val/4096)⟩
private def packed (r : Rows) : Word := Fin.ofNat 65536 (r.r0.val+16*r.r1.val+256*r.r2.val+4096*r.r3.val)
private theorem word_eq (w : Word) : packed (rows w)=w := by
  apply Fin.ext
  simp only [packed,rows,Fin.val_ofNat]
  have h := w.isLt
  omega
private theorem rows_eq (r : Rows) : rows (packed r)=r := by
  obtain ⟨a,b,c,d⟩ := r
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  simp only [packed,rows,Fin.val_ofNat]
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega

private def lo (r : Row) := r.val.testBit 0
private def hi (r : Row) : V := Fin.ofNat 8 (r.val/2)
private def row (b : Bool) (x : V) : Row := Fin.ofNat 16 (b.toNat+2*x.val)
private theorem row_eq : ∀ r : Row, row (lo r) (hi r)=r := by decide
private theorem lo_row : ∀ b x, lo (row b x)=b := by decide
private theorem hi_row : ∀ b x, hi (row b x)=x := by decide

private def v0 (v : V) := v.val.testBit 0
private def v1 (v : V) := v.val.testBit 1
private def v2 (v : V) := v.val.testBit 2
private def mkV (a b c : Bool) : V := Fin.ofNat 8 (a.toNat+2*b.toNat+4*c.toNat)
private theorem v_eq : ∀ v : V, mkV (v0 v) (v1 v) (v2 v)=v := by decide
private theorem vs0 : ∀ a b c, v0 (mkV a b c)=a := by decide
private theorem vs1 : ∀ a b c, v1 (mkV a b c)=b := by decide
private theorem vs2 : ∀ a b c, v2 (mkV a b c)=c := by decide

private def d0 (d : M) : V := Fin.ofNat 8 d.val
private def d1 (d : M) : V := Fin.ofNat 8 (d.val/8)
private def d2 (d : M) : V := Fin.ofNat 8 (d.val/64)
private def mkD (a b c : V) : M := Fin.ofNat 512 (a.val+8*b.val+64*c.val)
private theorem d_eq : ∀ d : M, mkD (d0 d) (d1 d) (d2 d)=d := by decide +kernel
private theorem ds0 : ∀ a b c, d0 (mkD a b c)=a := by decide +kernel
private theorem ds1 : ∀ a b c, d1 (mkD a b c)=b := by decide +kernel
private theorem ds2 : ∀ a b c, d2 (mkD a b c)=c := by decide +kernel

private def decode (r : Rows) : Block := ⟨lo r.r0,hi r.r0,mkV (lo r.r1) (lo r.r2) (lo r.r3),mkD (hi r.r1) (hi r.r2) (hi r.r3)⟩
private def encode (b : Block) : Rows := ⟨row b.a b.u,row (v0 b.v) (d0 b.d),row (v1 b.v) (d1 b.d),row (v2 b.v) (d2 b.d)⟩
private theorem decode_encode (b : Block) : decode (encode b)=b := by
  cases b; simp only [decode,encode,lo_row,hi_row,v_eq,d_eq]
private theorem encode_decode (r : Rows) : encode (decode r)=r := by
  cases r; simp only [decode,encode,vs0,vs1,vs2,ds0,ds1,ds2,row_eq]

/-- Row-major sixteen-bit encoding, with W11 the least significant bit. -/
def ofWord (w : Word) : Block := decode (rows w)
def toWord (b : Block) : Word := packed (encode b)
theorem to_of (w : Word) : toWord (ofWord w)=w := by simp only [ofWord,toWord,encode_decode,word_eq]
theorem of_to (b : Block) : ofWord (toWord b)=b := by simp only [ofWord,toWord,rows_eq,decode_encode]

theorem word_floor (w : Word) : 4608≤actualCount (ofWord w) := actual_floor _
theorem word_32_attains : actualCount (ofWord 32)=4608 := attains

theorem selected_total : actualCount (ofWord 0)=10752 := by
  change actualCount ⟨false,0,0,0⟩ = _
  rw [count_exact,bottom_only _ rfl rfl rfl]
  decide +kernel

end Matmul4x4.Proofs.SchurWord
'''.replace('private structure Rows where r0 : Row; r1 : Row; r2 : Row; r3 : Row','private structure Rows where\n  r0 : Row\n  r1 : Row\n  r2 : Row\n  r3 : Row'))
