import Matmul4x4.Proofs.WalshPairedSlots

namespace Matmul4x4.Proofs.WalshFastEnvelope
open Algebra CharacterRows EndpointStarBudget GlobalEndpointBudget TaggedAdjacency
open Pigeonhole WalshEndpointIdentity WalshEnvelope WalshPairedSlots
open InversePairingCharacter (failed failures)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def choices (t : F) : List (Nat × Nat) :=
  match t.val with
  | 0 => [(0, 0)]
  | 1 => [(43690, 8), (10282, 5), (10882, 5), (34984, 5), (41608, 5), (2600, 4), (8864, 4), (32906, 4), (33314, 4), (43010, 4), (162, 3), (522, 3), (35328, 3), (40992, 3), (2176, 2), (8200, 2)]
  | 2 => [(52428, 8), (3148, 5), (19588, 5), (32972, 5), (51336, 5), (16460, 4), (18624, 4), (33928, 4), (35844, 4), (50240, 4), (1216, 3), (17416, 3), (34880, 3), (49156, 3), (132, 2), (2056, 2)]
  | 3 => [(26214, 8), (1636, 5), (16934, 5), (25154, 5), (25696, 5), (1122, 4), (8740, 4), (9222, 4), (17922, 4), (24644, 4), (70, 3), (8226, 3), (9728, 3), (17412, 3), (576, 2), (16416, 2)]
  | 4 => [(61680, 8), (4336, 5), (28752, 5), (49328, 5), (57440, 5), (8368, 4), (24768, 4), (36944, 4), (45184, 4), (53280, 4), (12320, 3), (20608, 3), (32960, 3), (40976, 3), (96, 2), (16400, 2)]
  | 5 => [(23130, 8), (6736, 5), (16922, 5), (19010, 5), (20568, 5), (2632, 4), (4178, 4), (6154, 4), (18456, 4), (20994, 4), (74, 3), (2066, 3), (4616, 3), (22528, 3), (528, 2), (16448, 2)]
  | 6 => [(15420, 8), (3116, 5), (11284, 5), (12316, 5), (14376, 5), (2104, 4), (5168, 4), (7172, 4), (8244, 4), (13320, 4), (1048, 3), (4132, 3), (6160, 3), (9248, 3), (12, 2), (10240, 2)]
  | 7 => [(38550, 8), (5266, 5), (33814, 5), (37382, 5), (38528, 5), (660, 4), (1554, 4), (5252, 4), (32902, 4), (37392, 4), (642, 3), (1540, 3), (4116, 3), (32912, 3), (4098, 2), (33792, 2)]
  | 8 => [(65280, 8), (23808, 5), (39680, 5), (46592, 5), (58624, 5), (14592, 4), (18176, 4), (27136, 4), (44032, 4), (53760, 4), (3584, 3), (8960, 3), (28672, 3), (51200, 3), (5120, 2), (33024, 2)]
  | 9 => [(21930, 8), (4394, 5), (5282, 5), (17674, 5), (21888, 5), (394, 4), (5256, 4), (16552, 4), (17696, 4), (20514, 4), (416, 3), (1064, 3), (16514, 3), (20488, 3), (1026, 2), (4352, 2)]
  | 10 => [(13260, 8), (460, 5), (9092, 5), (12364, 5), (12936, 5), (588, 4), (4484, 4), (4928, 4), (8896, 4), (12552, 4), (776, 3), (4288, 3), (4612, 3), (8512, 3), (136, 2), (8196, 2)]
  | 11 => [(39270, 8), (6434, 5), (33094, 5), (36902, 5), (39232, 5), (2148, 4), (4194, 4), (6404, 4), (33120, 4), (34822, 4), (292, 3), (2114, 3), (4164, 3), (34848, 3), (258, 2), (36864, 2)]
  | 12 => [(4080, 8), (944, 5), (1264, 5), (2896, 5), (3680, 5), (1376, 4), (1808, 4), (2224, 4), (2752, 4), (3456, 4), (448, 3), (1664, 3), (2336, 3), (3088, 3), (80, 2), (544, 2)]
  | 13 => [(42330, 8), (1306, 5), (33098, 5), (42002, 5), (42304, 5), (1106, 4), (8280, 4), (8458, 4), (33104, 4), (41992, 4), (1096, 3), (8258, 3), (8464, 3), (32792, 3), (1280, 2), (32770, 2)]
  | 14 => [(49980, 8), (820, 5), (17176, 5), (49208, 5), (49700, 5), (556, 4), (16412, 4), (33036, 4), (33552, 4), (49440, 4), (296, 3), (16644, 3), (32788, 3), (33288, 3), (48, 2), (16896, 2)]
  | _ => [(27030, 8), (8596, 5), (10262, 5), (18820, 5), (26754, 5), (390, 4), (10498, 4), (16658, 4), (18576, 4), (24596, 4), (146, 3), (2320, 3), (16390, 3), (24832, 3), (2052, 2), (8320, 2)]
def visible (t : F) : List F :=
  match t.val with
  | 0 => []
  | 1 => [1, 3, 5, 7, 9, 11, 13, 15]
  | 2 => [2, 3, 6, 7, 10, 11, 14, 15]
  | 3 => [1, 2, 5, 6, 9, 10, 13, 14]
  | 4 => [4, 5, 6, 7, 12, 13, 14, 15]
  | 5 => [1, 3, 4, 6, 9, 11, 12, 14]
  | 6 => [2, 3, 4, 5, 10, 11, 12, 13]
  | 7 => [1, 2, 4, 7, 9, 10, 12, 15]
  | 8 => [8, 9, 10, 11, 12, 13, 14, 15]
  | 9 => [1, 3, 5, 7, 8, 10, 12, 14]
  | 10 => [2, 3, 6, 7, 8, 9, 12, 13]
  | 11 => [1, 2, 5, 6, 8, 11, 12, 15]
  | 12 => [4, 5, 6, 7, 8, 9, 10, 11]
  | 13 => [1, 3, 4, 6, 8, 10, 13, 15]
  | 14 => [2, 3, 4, 5, 8, 9, 14, 15]
  | _ => [1, 2, 4, 7, 8, 11, 13, 14]

def failureWord (t l : F) := (BitVec.ofBoolListLE ((finList 16).map (failed t l))).toNat
private theorem word_bit : ∀ t l f : F, (failureWord t l).testBit f.val = failed t l f := by decide
private theorem word_small : ∀ t l : F, failureWord t l<2^16 := by decide
private theorem present : ∀ t l : F, (failureWord t l, failures t l)∈choices t := by decide
private theorem vis : ∀ t : F, (finList 16).filter (fun f => charBit f t)=visible t := by decide

def best (h : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | a::xs => max (if a.1 &&& h=a.1 then a.2 else 0) (best h xs)

def score (h : Nat) (t : F) := best h (choices t)

private theorem best_mem (h m v : Nat) (xs : List (Nat × Nat)) (hm : (m,v)∈xs)
    (ok : m &&& h=m) : v ≤ best h xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hm with e|e
    · subst a; simpa only [best,ok,ite_true] using Nat.le_max_left v (best h xs)
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem score_upper (h : Nat) (t l : F) (ok : fits h t l=true) :
    failures t l ≤ score h t := by
  apply best_mem _ _ _ _ (present t l)
  apply Nat.eq_of_testBit_eq
  intro i; rw [Nat.testBit_and]
  by_cases hi : i<16
  · let f : F := ⟨i,hi⟩
    change ((failureWord t l).testBit f.val && high h f) = (failureWord t l).testBit f.val
    rw [word_bit]
    have hit := List.all_eq_true.mp ok f (mem_finList _)
    cases e : failed t l f <;> simp [e] at hit ⊢ <;> exact hit
  · have p : 2^16≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_small t l) p)]; rfl

def visibleCount (h : Nat) (t : F) := sumList (fun f => b2n (high h f)) (visible t)

theorem visible_correct (h : Nat) (t : F) : visibleCount h t=seen h t := by
  rw [visibleCount,←vis]
  unfold seen on
  generalize finList 16=fs
  induction fs with
  | nil => rfl
  | cons f fs ih => cases e : charBit f t <;> simp [e,ih]

/-- Both capacity computations depend solely on the high-set size and its
intersection with the eight visible characters of the fixed tag. -/
def capacity (h n q : Nat) (t : F) :=
  let w := 32+4*visibleCount h t
  let s := (w-(q+2*n))/8
  if q=0 ∧ 8*s+2*n=w ∧ s%2=1 then s-1 else s

theorem capacity_eq (h q : Nat) (t : F) :
    capacity h (totalH h) q t = if q=0 then pairedSlots h t else slots h q t := by
  by_cases z : q=0
  · subst q; simp [capacity,pairedSlots,slots,visible_correct]
  · simp [capacity,slots,z,visible_correct]

def room (h n q : Nat) := sumList (fun t : F =>
    if t≠0 ∧ 0<score h t then capacity h n q t else 0) (finList 16)

def over (h n q : Nat) := sumList (fun t : F => (score h t-2)*capacity h n q t) (finList 16)

end Matmul4x4.Proofs.WalshFastEnvelope
