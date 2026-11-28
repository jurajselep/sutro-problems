import Matmul4x4.Proofs.SaturatedTagData

namespace Matmul4x4.Proofs.SaturatedTagCheck
open SaturatedTagData

def row4 (t i : Nat) := (t >>> (4*i)) % 16

def rowMask (t : Nat) := (row4 t 0 != 0).toNat + 2*(row4 t 1 != 0).toNat +
    4*(row4 t 2 != 0).toNat + 8*(row4 t 3 != 0).toNat

def firstRow (t : Nat) :=
  if row4 t 0 != 0 then row4 t 0 else if row4 t 1 != 0 then row4 t 1 else
  if row4 t 2 != 0 then row4 t 2 else row4 t 3

def outer (a b : Nat) := (if a.testBit 0 then b else 0) +
  16*(if a.testBit 1 then b else 0) + 256*(if a.testBit 2 then b else 0) +
  4096*(if a.testBit 3 then b else 0)

/-- Each bit is the parity of the corresponding four-bit word. -/
def par4 (n : Nat) := (27030 : Nat).testBit (n % 16)

def hit (t m : Nat) : Bool :=
  let n := t &&& m
  (par4 n ^^ par4 (n >>> 4)) ^^ (par4 (n >>> 8) ^^ par4 (n >>> 12))

def off (t : Nat) (p : Pencil) := !(hit t p.s || hit t p.x || hit t p.y || hit t p.z)

def candidate (t : Nat) := catalogue[witness t - 1]?.getD default

def check (t : Nat) :=
  t==outer (rowMask t) (firstRow t) ||
    (0<witness t && witness t ≤ catalogue.size && off t (candidate t))

end Matmul4x4.Proofs.SaturatedTagCheck
