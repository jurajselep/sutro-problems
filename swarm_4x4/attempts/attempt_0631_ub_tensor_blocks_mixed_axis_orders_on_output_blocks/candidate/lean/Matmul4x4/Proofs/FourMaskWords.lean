namespace Matmul4x4.Proofs.FourMaskSound
abbrev F := Fin 16
def vmask (t : F) : Nat := (#[0,43690,52428,26214,61680,23130,15420,38550,65280,21930,13260,39270,4080,42330,49980,27030] : Array Nat)[t.val]?.getD 0
def dmask (h : F) : Nat := (#[0,18806,21480,6814,11736,25774,32304,14150,38204,56394,50900,36770,47332,61842,60172,41594] : Array Nat)[h.val]?.getD 0
def mmask (l : F × F) := vmask l.1 &&& dmask l.2
def support : List (F × F) → Nat
  | [] => 0
  | l::ls => vmask l.1 ||| support ls
def matchWord : List (F × F) → Nat
  | [] => 0
  | l::ls => mmask l ^^^ matchWord ls

def weight (mask : Nat) (fs : List F) := (fs.filter (fun f => mask.testBit f.val)).length

def leafOK (low : Nat) (t h : F) := ((vmask t ^^^ mmask (t,h)) &&& low) == 0
def pairOK (low : Nat) (t h u k : F) :=
  (((vmask t ||| vmask u) ^^^ (mmask (t,h) ^^^ mmask (u,k))) &&& low) == 0

end Matmul4x4.Proofs.FourMaskSound
