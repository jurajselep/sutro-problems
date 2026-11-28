import Matmul4x4.Proofs.SelectorSaturation
open Matmul4x4.Proofs Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.MatchingEndpoints
open Matmul4x4.Proofs.SelectorSaturation

def labels : List Label := (finList 16).flatMap (fun a => (finList 16).map (fun b => (a,b)))
def main : IO Unit := do
  for a in labels do
    if a.1.val > 0 then
      if allowed [a] then IO.println s!"L {a.1.val} {a.2.val}"
      for b in labels do
        if a.1.val < b.1.val && allowed [a,b] then
          IO.println s!"P {a.1.val} {a.2.val} {b.1.val} {b.2.val}"
