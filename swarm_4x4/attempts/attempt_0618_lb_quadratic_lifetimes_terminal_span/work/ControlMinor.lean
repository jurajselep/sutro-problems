import Matmul4x4.Proofs.OccurrenceCut
open Matmul4x4.Spec Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.OccurrenceCut

private def suffix : List Inst := [.mul 16 1 4, .copy 1 5, .mul 41 1 3, .mul 5 1 7, .mul 33 1 100, .mul 42 1 2, .copy 1 10, .mul 34 1 100, .mul 35 1 2, .mul 36 1 3, .mul 10 1 7, .copy 1 6, .mul 6 1 2, .mul 2 1 3, .mul 3 1 100, .mul 7 1 7, .copy 1 11, .mul 4 1 8, .add 11 2 4, .copy 2 17, .mul 4 1 2, .add 17 3 4, .copy 3 12, .mul 4 1 3, .add 12 6 4, .copy 4 13, .mul 1 1 4, .add 6 7 1, .copy 1 18, .mul 43 1 3, .mul 13 1 2, .mul 18 1 8, .mul 1 1 4, .add 7 10 1, .copy 1 19, .mul 10 1 3, .mul 19 1 8, .mul 44 1 2, .mul 1 1 4, .add 5 5 1, .copy 1 26, .mul 2 1 2, .add 2 16 2, .mul 16 1 3, .mul 3 1 8, .mul 1 1 4, .add 8 15 1, .copy 1 20, .mul 4 1 9, .add 20 3 4, .copy 3 21, .mul 4 1 3, .add 21 2 4, .copy 2 22, .mul 4 1 2, .add 22 8 4, .copy 4 23, .mul 1 1 4, .add 1 16 1, .add 23 25 1, .copy 1 24, .mul 15 1 3, .mul 24 1 4, .mul 8 1 9, .mul 1 1 2, .add 26 5 1, .copy 1 37, .mul 5 1 9, .mul 25 1 3, .mul 16 1 4, .mul 1 1 2, .add 7 7 1, .copy 1 27, .mul 4 1 4, .mul 3 1 3, .mul 9 1 9, .mul 1 1 2, .copy 2 38, .add 6 6 1, .mul 1 2 14, .add 1 9 1, .add 11 11 1, .copy 1 28, .copy 9 1, .mul 1 2 1, .add 1 3 1, .add 17 17 1, .copy 3 39, .mul 1 2 3, .add 1 4 1, .add 12 12 1, .copy 4 29, .mul 1 2 4, .copy 2 30, .add 6 6 1, .mul 1 2 14, .add 1 18 1, .add 1 5 1, .add 5 36 1, .mul 1 2 9, .add 1 25 1, .add 1 13 1, .add 13 34 1, .mul 1 2 4, .add 7 7 1, .mul 1 2 3, .copy 2 31, .add 1 43 1, .add 1 16 1, .add 16 35 1, .mul 1 2 9, .add 1 33 1, .add 1 15 1, .add 15 44 1, .mul 1 2 14, .add 1 19 1, .add 1 41 1, .add 8 8 1, .mul 1 2 3, .add 1 10 1, .add 1 24 1, .add 10 42 1, .mul 1 2 4, .add 2 26 1, .copy 1 32, .mul 3 1 3, .mul 9 1 9, .add 9 21 9, .mul 4 1 4, .mul 1 1 14, .add 1 20 1, .add 3 23 3, .add 1 40 1, .add 4 22 4]
private def outs : List Nat := [1,8,5,11,9,15,13,17,3,10,16,12,4,2,7,6]
private def wires : Nat → Nat
  | 1 => 1
  | 2 => 64
  | 3 => 8
  | 4 => 2
  | 5 => 4
  | 6 => 256
  | 7 => 16
  | 8 => 1024
  | 9 => 262144
  | 10 => 128
  | 11 => 512
  | 12 => 4096
  | 13 => 8192
  | 14 => 67108864
  | 15 => 34359738368
  | 17 => 2048
  | 18 => 16384
  | 19 => 32768
  | 20 => 131072
  | 21 => 524288
  | 22 => 1048576
  | 23 => 2097152
  | 24 => 4194304
  | 25 => 17179869184
  | 26 => 65536
  | 27 => 16777216
  | 28 => 134217728
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 37 => 8388608
  | 38 => 33554432
  | 39 => 268435456
  | 40 => 8589934592
  | 100 => 32
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem units : ∀ i : Fin 36, 2^i.val ∈ packedObservations outs suffix wires := by
  decide

theorem verified_fixed_cut : 36 ≤ (liveTau suffix outs).length :=
  live_of_packed_units outs suffix wires 36 units

#print axioms verified_fixed_cut
