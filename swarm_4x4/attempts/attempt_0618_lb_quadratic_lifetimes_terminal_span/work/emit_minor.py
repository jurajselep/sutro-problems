"""Emit a kernel-replayable unit minor for one physical suffix."""
from pathlib import Path
import sys

from path_certificate import transfer

def unit_assignment(rows):
    basis = {}
    selected = []
    for row in rows:
        rest, rhs = row, 1 << len(selected)
        while rest:
            p = rest.bit_length() - 1
            if p not in basis:
                basis[p] = (rest, rhs)
                selected.append(row)
                break
            b, h = basis[p]
            rest ^= b
            rhs ^= h
    wiring = {}
    for pivot, (row, rhs) in sorted(basis.items()):
        for used, unit in wiring.items():
            if row & (1 << used):
                rhs ^= unit
        wiring[pivot] = rhs
    for i,row in enumerate(selected):
        obs = 0
        for k,w in wiring.items():
            if row & (1 << k):
                obs ^= w
        assert obs == 1 << i
    return wiring, len(selected)

def emit(path, cut, out):
    _, _, _, _, rows, _ = transfer(path, cut)
    wiring, rank = unit_assignment(rows)
    inputs, *body, outputs = Path(path).read_text().splitlines()
    addresses = [int(a) for a in inputs.split(",")]
    ops = []
    for line in body:
        op, data = line.split()
        args = list(map(int, data.split(",")))
        addresses.append(args[0])
        ops.append(f".{op} " + " ".join(map(str,args)))
    assignment = {addresses[v]: word for v,word in wiring.items()}
    assert len(assignment) == len(wiring)
    out.write_text(f"""import Matmul4x4.Proofs.OccurrenceCut
open Matmul4x4.Spec Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.OccurrenceCut

private def suffix : List Inst := [{', '.join(ops[cut:])}]
private def outs : List Nat := [{outputs}]
private def wires : Nat → Nat
{chr(10).join(f'  | {a} => {word}' for a,word in sorted(assignment.items()))}
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem units : ∀ i : Fin {rank}, 2^i.val ∈ packedObservations outs suffix wires := by
  decide

theorem verified_fixed_cut : {rank} ≤ (liveTau suffix outs).length :=
  live_of_packed_units outs suffix wires {rank} units

#print axioms verified_fixed_cut
""")

if __name__ == "__main__":
    emit(sys.argv[1], int(sys.argv[2]), Path(sys.argv[3]))
