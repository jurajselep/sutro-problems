"""Emit 16 small tables of physical inverse failure masks and visible characters."""
from pathlib import Path
p=Path(__file__).resolve().parents[1]/'candidate/lean/Matmul4x4/Proofs/WalshFastEnvelope.lean'
inv=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
def v(f,t):return (f&t).bit_count()%2
def word(t,l):return sum(2**f for f in range(16) if v(f,t) and not v(l,inv[f]))
def emit(name,ty,fun):
    return f'def {name} (t : F) : {ty} :=\n  match t.val with\n'+''.join(f'  | {str(t) if t!=15 else "_"} => {fun(t)}\n' for t in range(16))
def rows(t):return '['+', '.join(f'({m}, {m.bit_count()})' for m in sorted({word(t,l) for l in range(16)},key=lambda x:(-x.bit_count(),x)))+']'
header=('import Matmul4x4.Proofs.WalshPairedSlots\n\nnamespace Matmul4x4.Proofs.WalshFastEnvelope\n'
        'open Algebra CharacterRows EndpointStarBudget GlobalEndpointBudget TaggedAdjacency\n'
        'open Pigeonhole WalshEndpointIdentity WalshEnvelope WalshPairedSlots\nopen InversePairingCharacter (failed failures)\n'
        'set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n')
tables=emit('choices','List (Nat × Nat)',rows)+emit('visible','List F',lambda t:[f for f in range(16) if v(f,t)])
p.write_text(header+tables+(Path(__file__).parent/'FastBody.lean').read_text())
