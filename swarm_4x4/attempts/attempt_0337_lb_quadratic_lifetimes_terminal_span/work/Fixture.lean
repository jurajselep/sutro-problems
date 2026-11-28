import Matmul4x4.Proofs.NestedResidency

namespace Matmul4x4.Proofs.NestedResidency.Fixture

open Matmul4x4.Spec

def program : Program := {
  inputs := [1, 3, 5, 29, 16, 17, 18, 33, 19, 20, 21, 37, 38, 39, 40, 41, 2, 7, 10, 13, 4, 8, 11, 14, 6, 9, 12, 15, 22, 55, 56, 57],
  ops := [
    .copy 1 1,
    .copy 2 2,
    .mul 23 1 2,
    .copy 3 3,
    .copy 4 4,
    .mul 24 3 4,
    .add 23 23 24,
    .copy 5 5,
    .copy 6 6,
    .mul 24 5 6,
    .add 68 23 24,
    .copy 7 7,
    .mul 23 1 7,
    .copy 8 8,
    .mul 24 3 8,
    .add 23 23 24,
    .copy 9 9,
    .mul 24 5 9,
    .add 23 23 24,
    .copy 10 10,
    .mul 24 1 10,
    .copy 11 11,
    .mul 25 3 11,
    .add 24 24 25,
    .copy 12 12,
    .mul 25 5 12,
    .add 84 24 25,
    .copy 13 13,
    .mul 1 1 13,
    .copy 14 14,
    .mul 3 3 14,
    .add 1 1 3,
    .copy 3 15,
    .mul 5 5 3,
    .add 1 1 5,
    .copy 5 16,
    .mul 15 5 2,
    .copy 16 17,
    .mul 17 16 4,
    .add 15 15 17,
    .copy 17 18,
    .mul 18 17 6,
    .add 15 15 18,
    .mul 18 5 7,
    .mul 24 16 8,
    .add 18 18 24,
    .mul 24 17 9,
    .add 18 18 24,
    .mul 24 5 10,
    .mul 25 16 11,
    .add 24 24 25,
    .mul 25 17 12,
    .add 24 24 25,
    .mul 5 5 13,
    .mul 16 16 14,
    .add 5 5 16,
    .mul 16 17 3,
    .add 5 5 16,
    .copy 16 19,
    .mul 17 16 2,
    .copy 19 20,
    .mul 20 19 4,
    .add 17 17 20,
    .copy 20 21,
    .mul 21 20 6,
    .add 17 17 21,
    .mul 21 16 7,
    .mul 25 19 8,
    .add 21 21 25,
    .mul 25 20 9,
    .add 128 21 25,
    .mul 21 16 10,
    .mul 25 19 11,
    .add 21 21 25,
    .mul 25 20 12,
    .add 21 21 25,
    .mul 16 16 13,
    .mul 19 19 14,
    .add 16 16 19,
    .mul 19 20 3,
    .add 16 16 19,
    .copy 19 38,
    .mul 2 19 2,
    .copy 20 39,
    .mul 4 20 4,
    .add 2 2 4,
    .copy 4 40,
    .mul 6 4 6,
    .add 2 2 6,
    .mul 6 19 7,
    .mul 7 20 8,
    .add 6 6 7,
    .mul 7 4 9,
    .add 6 6 7,
    .mul 7 19 10,
    .mul 8 20 11,
    .add 7 7 8,
    .mul 8 4 12,
    .add 7 7 8,
    .mul 8 19 13,
    .mul 9 20 14,
    .add 8 8 9,
    .mul 3 4 3,
    .add 3 8 3,
    .copy 4 29,
    .copy 8 22,
    .mul 9 4 8,
    .add 9 68 9,
    .copy 10 55,
    .mul 11 4 10,
    .add 11 23 11,
    .copy 12 56,
    .mul 13 4 12,
    .add 13 84 13,
    .copy 14 57,
    .mul 4 4 14,
    .add 1 1 4,
    .copy 4 33,
    .mul 19 4 8,
    .add 15 15 19,
    .mul 19 4 10,
    .add 18 18 19,
    .mul 19 4 12,
    .add 19 24 19,
    .mul 4 4 14,
    .add 4 5 4,
    .copy 5 37,
    .mul 20 5 8,
    .add 17 17 20,
    .mul 20 5 10,
    .add 20 128 20,
    .mul 22 5 12,
    .add 21 21 22,
    .mul 5 5 14,
    .add 5 16 5,
    .copy 16 41,
    .mul 8 16 8,
    .add 2 2 8,
    .mul 8 16 10,
    .add 6 6 8,
    .mul 8 16 12,
    .add 7 7 8,
    .mul 8 16 14,
    .add 3 3 8,
  ],
  outputs := [9, 11, 13, 1, 15, 18, 19, 4, 17, 20, 21, 5, 2, 6, 7, 3] }

-- Read and write phases are distinct. Repeated sources increment the weight twice.
private def initVersions (homes : List Nat) : List (Nat × Version) :=
  homes.zipIdx |>.map fun (a, i) => (a, ⟨i, 0, 0, 0⟩)

private def mark (vs : List (Nat × Version)) (a t : Nat) :
    List (Nat × Version) :=
  match vs with
  | [] => []
  | (b, v) :: rest =>
    if a = b then (b, { v with last := t, weight := v.weight + 1 }) :: rest
    else (b, v) :: mark rest a t

private def ssa (p : Program) : List Version := Id.run do
  let mut vs := initVersions p.inputs |>.reverse
  let mut t := 0
  for inst in p.ops do
    t := t + 2
    let (dst, src) := match inst with
      | .copy d a => (d, [a])
      | .mul d a b | .add d a b | .sub d a b => (d, [a,b])
    for a in src do
      vs := mark vs a (t - 1)
    vs := (dst, ⟨p.inputs.length + t / 2 - 1, t, t, 0⟩) :: vs
  for a in p.outputs do
    vs := mark vs a (t + 1)
  return vs.reverse.map Prod.snd

set_option maxRecDepth 16000
set_option maxHeartbeats 0

example : scoreMatmul 4 program = some 1038 := by decide

def versions := ssa program

def prices2 : List Price := [
  ⟨46, .low, 1⟩,
  ⟨84, .low, 1⟩,
  ⟨90, .low, 1⟩,
  ⟨116, .middle, 2⟩,
  ⟨130, .low, 1⟩,
  ⟨136, .low, 1⟩,
  ⟨146, .low, 1⟩,
  ⟨264, .low, 1⟩,
]

theorem weighted2 (assign : Version → Band)
    (hc : ∀ p ∈ prices2, spentOnCut versions assign p ≤ capacity p * p.amount) :
    65 ≤ read16 versions assign + 2 * read25 versions assign := by
  have h := weighted_reads versions prices2 assign 2 hc
  have hcert :
      (1 + 2) * (versions.map Version.weight).sum =
        65 + capacityPrice prices2 + (versions.map (slack prices2 2)).sum := by
    decide
  rw [hcert] at h
  omega

def prices4 : List Price := [
  ⟨12, .low, 1⟩,
  ⟨84, .low, 1⟩,
  ⟨90, .low, 1⟩,
  ⟨94, .low, 1⟩,
  ⟨116, .middle, 3⟩,
  ⟨130, .low, 1⟩,
  ⟨136, .low, 1⟩,
  ⟨140, .low, 1⟩,
  ⟨146, .low, 1⟩,
  ⟨162, .middle, 1⟩,
  ⟨174, .low, 1⟩,
  ⟨264, .low, 1⟩,
]

theorem weighted4 (assign : Version → Band)
    (hc : ∀ p ∈ prices4, spentOnCut versions assign p ≤ capacity p * p.amount) :
    92 ≤ read16 versions assign + 4 * read25 versions assign := by
  have h := weighted_reads versions prices4 assign 4 hc
  have hcert :
      (1 + 4) * (versions.map Version.weight).sum =
        92 + capacityPrice prices4 + (versions.map (slack prices4 4)).sum := by
    decide
  rw [hcert] at h
  omega

theorem at13 (assign : Version → Band)
    (hc : ∀ p ∈ prices4, spentOnCut versions assign p ≤ capacity p * p.amount)
    (h : read25 versions assign ≤ 13) : 40 ≤ read16 versions assign := by
  have := weighted4 assign hc
  omega

#print axioms weighted_reads
#print axioms at13

end Matmul4x4.Proofs.NestedResidency.Fixture

