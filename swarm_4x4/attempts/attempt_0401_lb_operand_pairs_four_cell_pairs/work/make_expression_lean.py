"""Unroll the six scalar experiments and prove their signed sum is invariant modulo four."""
from pathlib import Path

from carry_probe import parse

root = Path(__file__).parent
inputs, ops, outputs = parse(root / "winograd49_obstructed.ir")
cases = [(4, 4, 16), (4, 4, 17), (4, 12, 16), (5, 4, 17), (6, 4, 16), (12, 12, 16)]


def add(left, right):
    if left == "0":
        return right
    if right == "0":
        return left
    return f"(.add {literal(left)} {literal(right)})"


def mul(left, right):
    if left == "0" or right == "0":
        return "0"
    if left == "1":
        return right
    if right == "1":
        return left
    return f"(.mul {literal(left)} {literal(right)})"


def literal(expression):
    return f"(.const ({expression}))" if expression.lstrip("-").isdigit() else expression


def output_expr(out, ia, ib):
    state = {addr: str(int(i in (ia, ib))) for i, addr in enumerate(inputs)}
    for i, (op, dst, *src) in enumerate(ops):
        left = state[src[0]]
        if op == "copy":
            result = left
        elif op == "mul":
            result = mul(left, state[src[1]])
        else:
            result = add(left, mul(f"(.var {i})", state[src[1]]))
        state[dst] = result
    return state[outputs[out]]


result = str(-sum(a // 4 == o // 4 and b == 16 + 4 * (a % 4) + o % 4
                  for o, a, b in cases))
for case in cases:
    result = add(result, output_expr(*case))
signs = [i for i, op in enumerate(ops) if op[0] in ("add", "sub")]
negative = [i for i, op in enumerate(ops) if op[0] == "sub"]

script = f"""import Matmul4x4.Proofs.SignLift

open Matmul4x4.SignLift

private def expr : Expr := {result}
private def sites : List Nat := {signs}
private def negative : List Nat := {negative}

private def base (i : Nat) : Int := if negative.contains i then -1 else 1
private def changed (j i : Nat) : Int := if j == i then -base i else 0
private def difference (j : Nat) : Int :=
  expr.eval (fun i => base i + 2 * changed j i) - expr.eval base

private theorem baseResidue : expr.eval base % 4 = 2 := by decide
private theorem differences : sites.all (fun j => difference j % 4 == 0) = true := by decide

private theorem sumDifferences (selected : List Nat)
    (h : ∀ i ∈ selected, i ∈ sites) :
    ((selected.map difference).sum : Int) % 4 = 0 := by
  induction selected with
  | nil => decide
  | cons i rest ih =>
    have hi : (difference i % 4 == 0) = true :=
      (List.all_eq_true.mp differences) i (h i (by simp))
    have hr := ih (fun j hj => h j (by simp [hj]))
    simp only [beq_iff_eq] at hi
    simp only [List.map_cons, List.sum_cons]
    omega

theorem WinogradRewire.no_lift (selected : List Nat)
    (h : ∀ i ∈ selected, i ∈ sites) :
    expr.eval (fun i => base i + 2 * sumChanges (selected.map changed) i) % 4 = 2 := by
  obtain ⟨r, hr⟩ := expr.independent_changes base (selected.map changed)
  simp only [List.map_map] at hr
  change _ - expr.eval base = (selected.map difference).sum + 4*r at hr
  have hs := sumDifferences selected h
  have hb := baseResidue
  omega

#print axioms WinogradRewire.no_lift
"""
(root / "ExpressionCarry.lean").write_text(script)
