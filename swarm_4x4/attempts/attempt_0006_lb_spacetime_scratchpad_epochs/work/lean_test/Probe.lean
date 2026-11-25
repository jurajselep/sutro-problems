import Matmul4x4.Locked.Spec
import Matmul4x4.UpperBound

open Matmul4x4.Spec Matmul4x4.UpperBound

def instSrcs : Inst → List Nat
  | .copy _ s => [s]
  | .add _ s1 s2 => [s1, s2]
  | .sub _ s1 s2 => [s1, s2]
  | .mul _ s1 s2 => [s1, s2]

def instDst : Inst → Nat
  | .copy d _ => d
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d

def opsReadsAbove (S : Nat) (p : Program) : Nat :=
  p.ops.foldl (fun acc i => acc + (instSrcs i).countP (· > S)) 0

def exitReadsAbove (S : Nat) (p : Program) : Nat :=
  p.outputs.countP (· > S)

#eval show IO Unit from do
  let p := bestProgram
  let tiers := [0, 1, 4, 9, 16, 25, 36]
  let mut tot := 0
  for S in tiers do
    let ro := opsReadsAbove S p
    let re := exitReadsAbove S p
    tot := tot + ro + re
    IO.println s!"S={S}: total={ro+re} (ops={ro}, exit={re})"
  IO.println s!"Sum of tiers = {tot}, Program.cost = {p.cost}"

  -- Also check epoch cuts on bestProgram for S in [1, 4, 9, 16, 25]:
  -- Suppose we split ops into epochs each having at most K reads > S. How many epochs?
  -- Wait: that's just floor(opsReadsAbove S / (K+1)) + 1!
  -- Let's also check: how many ops are mul vs add/sub vs copy, and how many reads > S come from inputs vs non-inputs!
  for S in [0, 1, 4, 9, 16, 25] do
    let mut overwritten : List Nat := []
    let mut firstInReads := 0
    let mut repeatInReads := 0
    let mut compReads := 0
    let mut readInSet : List Nat := []
    for inst in p.ops do
      for s in instSrcs inst do
        if s > S then
          if p.inputs.contains s && !(overwritten.contains s) then
            if !(readInSet.contains s) then
              firstInReads := firstInReads + 1
              readInSet := s :: readInSet
            else
              repeatInReads := repeatInReads + 1
          else
            compReads := compReads + 1
      let d := instDst inst
      if !(overwritten.contains d) then
        overwritten := d :: overwritten
    IO.println s!"S={S} breakdown: firstIn={firstInReads}, repeatIn={repeatInReads}, comp={compReads}"
