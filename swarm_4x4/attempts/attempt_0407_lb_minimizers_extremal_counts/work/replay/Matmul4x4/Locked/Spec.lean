/-
  LOCKED SPECIFICATION: Simplified Bill Dally v0 Model for 4x4 Matrix Multiplication.
  Matches `matmul/matmul.py` (`score_4x4`) line-for-line.
  DO NOT EDIT: SHA-256 verified by the locked harness evaluator before and after every run.
-/

namespace Matmul4x4.Spec

/-- Structural helper computing the smallest `t ≥ cur` with `a ≤ t * t` (`fuel ≥ a` suffices). -/
def ceilSqrtAux : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | fuel + 1, a, t => if a ≤ t * t then t else ceilSqrtAux fuel a (t + 1)

/-- Cost of reading positive integer address `a ≥ 1`: `⌈√a⌉`. -/
def addrCost (a : Nat) : Nat :=
  ceilSqrtAux a a 1

/-- Instructions in the v0 IR (2-operand `op d, s2` is `op d, d, s2`). -/
inductive Inst where
  | copy (dst src : Nat)
  | add  (dst s1 s2 : Nat)
  | sub  (dst s1 s2 : Nat)
  | mul  (dst s1 s2 : Nat)
  deriving Repr, DecidableEq

/-- A complete v0 IR program: input addresses, instruction list, output addresses. -/
structure Program where
  inputs  : List Nat
  ops     : List Inst
  outputs : List Nat
  deriving Repr, DecidableEq

/-- A monomial is a sorted list of variable indices `0..31`. -/
abbrev Monom := List Nat

/-- Sparse integer polynomial: canonical sorted list of `(monom, coeff)` with `coeff ≠ 0`. -/
abbrev Poly := List (Monom × Int)

/-- Lexicographic order on monomials (length first, then elementwise, or standard lex). -/
def monomLt : Monom → Monom → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else monomLt xs ys

/-- Insert/accumulate `(m, c)` into a canonical `Poly`. -/
def polyInsert (m : Monom) (c : Int) : Poly → Poly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let c'' := c' + c
      if c'' == 0 then rest else (m', c'') :: rest
    else if monomLt m m' then
      if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: polyInsert m c rest

/-- Add `p + sign * q` (`_poly_add` in `matmul.py`). -/
def polyAddSign (p q : Poly) (sign : Int) : Poly :=
  q.foldl (fun acc (m, c) => polyInsert m (sign * c) acc) p

def polyAdd (p q : Poly) : Poly := polyAddSign p q 1
def polySub (p q : Poly) : Poly := polyAddSign p q (-1)

/-- Insert `x` into a sorted monomial list by pure structural recursion. -/
def insertSorted (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Sort two concatenated sorted monomials into sorted order (`tuple(sorted(m1 + m2))`). -/
def monomMul : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertSorted x (monomMul xs ys)

/-- Maximum degree among non-zero terms of `p` (`max(map(len, p))`). -/
def maxDeg (p : Poly) : Nat :=
  p.foldl (fun d (m, _) => Nat.max d m.length) 0

/-- Multiply two polynomials with degree gate `maxDeg p + maxDeg q ≤ 2` (`_poly_mul` in `matmul.py`). -/
def polyMulChecked (p q : Poly) : Option Poly :=
  if p.isEmpty || q.isEmpty then
    some []
  else if maxDeg p + maxDeg q > 2 then
    none
  else
    some <| p.foldl (fun acc (m1, c1) =>
      q.foldl (fun acc2 (m2, c2) =>
        polyInsert (monomMul m1 m2) (c1 * c2) acc2
      ) acc
    ) []

/-- Memory state: association list (or finite map) from address to `Poly`. -/
abbrev Mem := List (Nat × Poly)

def memGet (mem : Mem) (a : Nat) : Option Poly :=
  match mem.find? (fun kv => kv.1 == a) with
  | some (_, v) => some v
  | none => none

def memSet (mem : Mem) (a : Nat) (v : Poly) : Mem :=
  (a, v) :: mem.filter (fun kv => kv.1 != a)

/-- Check pairwise distinctness of a list of natural numbers. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-- Execute one instruction (`_simulate` loop body in `matmul.py`). -/
def stepInst (mem : Mem) (cost : Nat) (inst : Inst) : Option (Mem × Nat) :=
  match inst with
  | .copy dst src =>
    if dst < 1 || src < 1 then none
    else match memGet mem src with
      | none => none
      | some v => some (memSet mem dst v, cost + addrCost src)
  | .add dst s1 s2 =>
    if dst < 1 || s1 < 1 || s2 < 1 then none
    else match memGet mem s1, memGet mem s2 with
      | some v1, some v2 => some (memSet mem dst (polyAdd v1 v2), cost + addrCost s1 + addrCost s2)
      | _, _ => none
  | .sub dst s1 s2 =>
    if dst < 1 || s1 < 1 || s2 < 1 then none
    else match memGet mem s1, memGet mem s2 with
      | some v1, some v2 => some (memSet mem dst (polySub v1 v2), cost + addrCost s1 + addrCost s2)
      | _, _ => none
  | .mul dst s1 s2 =>
    if dst < 1 || s1 < 1 || s2 < 1 then none
    else match memGet mem s1, memGet mem s2 with
      | some v1, some v2 =>
        match polyMulChecked v1 v2 with
        | some prod => some (memSet mem dst prod, cost + addrCost s1 + addrCost s2)
        | none => none
      | _, _ => none

def runOps (mem : Mem) (cost : Nat) : List Inst → Option (Mem × Nat)
  | [] => some (mem, cost)
  | inst :: rest =>
    match stepInst mem cost inst with
    | some (mem', cost') => runOps mem' cost' rest
    | none => none

def collectOutputs (mem : Mem) (cost : Nat) : List Nat → Option (List Poly × Nat)
  | [] => some ([], cost)
  | a :: rest =>
    if a < 1 then none
    else match memGet mem a, collectOutputs mem (cost + addrCost a) rest with
      | some v, some (vs, finalCost) => some (v :: vs, finalCost)
      | _, _ => none

/-- Full symbolic simulation (`_simulate` in `matmul.py`). -/
def simulate (p : Program) (inPolys : List Poly) : Option (List Poly × Nat) :=
  if p.inputs.length != inPolys.length then none
  else if !(p.inputs.all (· ≥ 1)) then none
  else if !(allDistinct p.inputs) then none
  else
    let initMem : Mem := List.zip p.inputs inPolys
    match runOps initMem 0 p.ops with
    | none => none
    | some (finalMem, opsCost) => collectOutputs finalMem opsCost p.outputs

/-- Symbolic inputs for `n × n` matmul (`_symbolic_matmul` in `matmul.py`). -/
def symbolicInputs (n : Nat) : List Poly :=
  (List.range (2 * n * n)).map (fun v => [([v], 1)])

/-- Expected symbolic outputs for `n × n` matmul (`_symbolic_matmul` in `matmul.py`). -/
def expectedMatmulOutputs (n : Nat) : List Poly :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl (fun acc k =>
        let u := i * n + k
        let v := n * n + k * n + j
        polyInsert [u, v] 1 acc
      ) []

/-- Exact scorer matching `matmul._score_n(ir, n)`: returns `some cost` iff valid & exact. -/
def scoreMatmul (n : Nat) (p : Program) : Option Nat :=
  match simulate p (symbolicInputs n) with
  | none => none
  | some (actual, cost) =>
    if actual == expectedMatmulOutputs n then some cost else none

/-- Static read cost of a program (matches `some cost` whenever `scoreMatmul` succeeds). -/
def instReadCost : Inst → Nat
  | .copy _ src => addrCost src
  | .add _ s1 s2 => addrCost s1 + addrCost s2
  | .sub _ s1 s2 => addrCost s1 + addrCost s2
  | .mul _ s1 s2 => addrCost s1 + addrCost s2

def Program.cost (p : Program) : Nat :=
  (p.ops.foldl (fun acc i => acc + instReadCost i) 0) +
  (p.outputs.foldl (fun acc a => acc + addrCost a) 0)

/-- Predicate: `p` is a valid 4x4 matrix multiplication program under `matmul.score_4x4`. -/
def ValidMatmul4x4 (p : Program) : Prop :=
  scoreMatmul 4 p = some p.cost

end Matmul4x4.Spec
