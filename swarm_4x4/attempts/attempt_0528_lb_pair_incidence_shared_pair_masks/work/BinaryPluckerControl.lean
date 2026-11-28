import Matmul4x4.Proofs.LeafCharacterInverses

namespace Matmul4x4.Proofs.BinaryPluckerControl

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private def columns : Array Nat := #[973466870, 1687653355, 1164529103, 1632153709, 884858158, 1939243538, 552050605, 1916604852, 364374422, 1208357608, 569048097, 933029126, 383419176, 594448004, 2002703641, 299670368, 709234919, 2080997090, 1643283620, 933936443, 483005440, 486497017, 1877282028, 1901222851, 1354104311, 1234416108, 2084674608, 114874235, 1974060805, 887999062, 472837377, 2793491126, 172357979, 586074623, 912670964, 2891111419, 1029570964, 520332154, 1524309850, 4012595860, 539629301, 2827596387, 2857444381, 3745637287, 3666795295, 2308988414, 3272264803, 2026621614, 1004547715, 3393798150]
private def edges : Array (Nat × Nat × Nat) := #[
  (0, 33, 1),
  (1, 28, 1),
  (29, 30, 1),
  (31, 32, 1),
  (2, 3, 2),
  (4, 28, 2),
  (5, 29, 3),
  (6, 7, 3),
  (8, 10, 6),
  (9, 11, 6),
  (12, 13, 7),
  (14, 15, 7),
  (16, 19, 10),
  (17, 18, 10),
  (20, 21, 11),
  (22, 23, 11),
  (24, 25, 14),
  (26, 32, 15),
  (27, 31, 15),
  (30, 33, 15),
  (34, 35, 4),
  (36, 40, 4),
  (37, 39, 4),
  (38, 41, 4),
  (34, 36, 9),
  (35, 37, 9),
  (38, 39, 12),
  (40, 48, 12),
  (41, 49, 12),
  (46, 47, 12),
  (42, 47, 5),
  (43, 45, 5),
  (44, 48, 5),
  (46, 49, 5),
  (42, 45, 8),
  (43, 44, 8)]

private def compressed (selector : Nat) : Array Nat := Id.run do
  let mut rows := Array.replicate 32 0
  for (u, v, tag) in edges do
    if CharacterRows.charBit ⟨selector % 16, by omega⟩
        ⟨tag % 16, by omega⟩ then
      let left := columns[u]!
      let right := columns[v]!
      for i in [0:32] do
        let row := (if left.testBit i then right else 0) ^^^
          (if right.testBit i then left else 0)
        rows := rows.modify i (· ^^^ row)
  return rows

private def fullRank (rows : Array Nat) : Bool := Id.run do
  let mut rows := rows
  for j in [0:32] do
    let mut pivot := 32
    for k in [j:32] do
      if rows[k]!.testBit j then
        pivot := k
        break
    if pivot == 32 then return false
    rows := rows.swapIfInBounds j pivot
    for i in [j+1:32] do
      if rows[i]!.testBit j then
        rows := rows.modify i (· ^^^ rows[j]!)
  return true

theorem rankFeasible : ∀ s : Fin 15, fullRank (compressed (s.val + 1)) = true := by
  decide +kernel

#print axioms rankFeasible

end Matmul4x4.Proofs.BinaryPluckerControl
