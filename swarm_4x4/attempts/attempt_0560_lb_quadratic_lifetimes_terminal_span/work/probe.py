"""Replay the all-output unopened-input contraction over GF(2)."""
from functools import cache
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0541_*/work"))))
from ir_replay import LINEAR, add, replay
from matmul.matmul import _parse


def rank(vectors):
    basis = {}
    for v in vectors:
        add(basis, v)
    return len(basis)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@cache
def character_quota(unopened):
    a_rows = [[i for i in range(4) if unopened >> (4*i+k) & 1] for k in range(4)]
    b_masks = [(unopened >> (16+4*k)) & 15 for k in range(4)]
    min_internal = 16
    for tag in range(1 << 16):
        rows = [(tag >> (4*i)) & 15 for i in range(4)]
        if rank(rows) == 4:
            internal = sum(rank(rows[i] & mask for i in indices)
                           for indices, mask in zip(a_rows, b_masks))
            min_internal = min(min_internal, internal)
    return unopened.bit_count() - min_internal


def probe(path, fixture=False, all_cuts=False):
    cost, states, ops, _ = replay(path)
    inputs, _, outputs = _parse(path.read_text())
    unopened = []
    original = dict(zip(inputs, range(32), strict=True))
    mask = LINEAR
    for _, dst, src in ops:
        unopened.append(mask)
        for address in src:
            if address in original:
                mask &= ~(1 << original[address])
        original.pop(dst, None)
    unopened.append(mask)
    assert not mask
    first_seven = next((i for i, u in enumerate(unopened) if u.bit_count() == 7), None)
    # The backward propagation stops at multiplication results.
    current = {addr: 1 << o for o, addr in enumerate(outputs)}
    products = []
    pure = {}
    critical = None
    for k in reversed(range(len(ops))):
        op, dst, src = ops[k]
        a, *rest = (states[k][addr] for addr in src)
        tag = current.pop(dst, 0)
        if op == "mul":
            if tag and a and rest[0]:
                assert a <= LINEAR and rest[0] <= LINEAR
                products.append((k,a,rest[0],tag))
        else:
            for address in src:
                current[address] = current.get(address, 0) ^ tag
        for val in (a, *rest):
            # Pure-read rank uses only off-diagonal quadratic coefficients.
            if all(((val >> (32 + i*32 + j)) & 1) == 0
                   for i in range(32) for j in range(i+1,32)):
                add(pure, val & LINEAR)
        if critical is None and len(pure) == 32:
            critical = k
    assert critical is not None
    checkpoints = [("seven", first_seven), ("critical", critical)]
    if all_cuts:
        checkpoints = [("sweep", i) for i in range(len(ops))]
    for label, cut in checkpoints:
        if cut is None:
            continue
        target = [0] * 32
        u_mask = unopened[cut]
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    a, b = 4*i+k, 16+4*k+j
                    for u,v in [(a,b),(b,a)]:
                        if u_mask >> u & 1:
                            target[v] ^= 1 << (16*u + 4*i+j)
        groups = {i % 4 if i < 16 else 4 + (i-16)//4 for i in bits(u_mask)}
        t_rank = rank(target)
        assert t_rank == 4*len(groups)
        observed = [0] * 32
        counts = [0,0,0]
        support_sizes = []
        for k,a,b,tag in products:
            ar, br = a & u_mask, b & u_mask
            if k < cut:
                assert not (ar | br)
                continue
            contraction = [0] * 32
            touched = 0
            for u in bits(ar | br):
                partner = (b if ar >> u & 1 else 0) ^ (a if br >> u & 1 else 0)
                touched += bool(partner)
                for v in bits(partner):
                    contraction[v] ^= tag << (16*u)
            r = rank([ar, br])
            assert rank(contraction) <= r
            for v,row in enumerate(contraction):
                observed[v] ^= row
            counts[r] += 1
            if touched:
                support_sizes.append(touched)
        assert observed == target
        old = character_quota(u_mask)
        new = max(0, t_rank - counts[2])
        four_use_packed = 0
        needed = 4*u_mask.bit_count()
        for size in sorted(support_sizes, reverse=True):
            if needed <= 0:
                break
            four_use_packed += 1
            needed -= size
        assert needed <= 0
        assert max(old,new) <= counts[1] + counts[2]
        if fixture and t_rank:
            emit_fixture(label, u_mask, products, cut, t_rank, counts, old, new)
        print(f"{cost} {label} cut={cut} |U|={u_mask.bit_count()} rank={t_rank} "
              f"single={counts[1]} double={counts[2]} character={old} flat={new} "
              f"packed_four_use={four_use_packed} delta={new-old} joint_delta={new-max(old,four_use_packed)}", flush=True)


def emit_fixture(label, mask, products, cut, t_rank, counts, old, floor):
    # One explicit target column for every partner coordinate that is visible.
    witnesses = {}
    for u in bits(mask):
        if u < 16:
            i, k = divmod(u, 4)
            for j in range(4):
                witnesses[16+4*k+j] = (u, 4*i+j)
        else:
            k, j = divmod(u-16, 4)
            for i in range(4):
                witnesses[4*i+k] = (u, 4*i+j)
    assert len(witnesses) == t_rank
    rows = sorted(witnesses)
    us = [witnesses[v][0] for v in rows]
    outs = [witnesses[v][1] for v in rows]
    tagged = ",\n  ".join(f"⟨form {a}, form {b}, outputMask {tag}⟩"
                           for k,a,b,tag in sorted(products) if k >= cut)
    (WORK / f"Fixture_{label}.lean").write_text(f"""import Matmul4x4.Proofs.UnopenedFlattening

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.UnopenedFlattening
namespace FlatteningFixture_{label}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def form (mask : Nat) : LinVec := fun i => mask.testBit i.val
private def outputMask (mask : Nat) (i : Fin 16) : Bool := mask.testBit i.val
private def unopened : LinVec := form {mask}
private def products : List TaggedProduct := [
  {tagged}
]
private def u (i : Fin {t_rank}) : Fin 32 := ({us} : List (Fin 32))[i.val]!
private def row (i : Fin {t_rank}) : Fin 32 := ({rows} : List (Fin 32))[i.val]!
private def out (i : Fin {t_rank}) : Fin 16 := ({outs} : List (Fin 16))[i.val]!

private theorem validInput : ∀ i, unopened (u i) = true := by decide
private theorem distinctRows : ∀ i j, row i = row j → i = j := by decide
private theorem columns : ∀ i (j : Fin 32),
    totalColumn products (u i) (out i) j = unitVec (row i) j := by decide
theorem observed_touching : touching unopened products = {counts[1]+counts[2]} := by decide
theorem observed_double : double unopened products = {counts[2]} := by decide

theorem fixture_floor : {floor} ≤ touching unopened products := by
  have h := touching_quota unopened products u row out validInput distinctRows
    (fun i => funext (columns i))
  rw [observed_double] at h
  omega

#print axioms fixture_floor

end FlatteningFixture_{label}
""")


if __name__ == "__main__":
    fixture = "--fixture" in sys.argv
    all_cuts = "--all-cuts" in sys.argv
    for arg in sys.argv[1:]:
        if not arg.startswith("--"):
            probe(Path(arg), fixture, all_cuts)
