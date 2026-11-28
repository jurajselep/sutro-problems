"""Tighten the cut span by collapsing equal (quadratic, linear) pairs."""
from pathlib import Path

p = Path(__file__).with_name("LoomisWhitney.lean")
s = p.read_text()
start = s.index("noncomputable def stepWrQZReads")
s = s[:start] + '''private noncomputable def uniqueHybridPairs : List (QuadForm × LinVec) → List (QuadForm × LinVec)
  | [] => []
  | x :: rest =>
    let tail := uniqueHybridPairs rest
    if x ∈ tail then tail else x :: tail

private theorem mem_uniqueHybridPairs (x : QuadForm × LinVec)
    (xs : List (QuadForm × LinVec)) : x ∈ uniqueHybridPairs xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueHybridPairs]
  | cons y rest ih =>
    by_cases hy : y ∈ uniqueHybridPairs rest
    · have hrest := (mem_uniqueHybridPairs_aux ih hy)
      simp only [uniqueHybridPairs, if_pos hy, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun hxy => hxy ▸ hrest) id⟩
    · simp [uniqueHybridPairs, hy, ih]

private theorem uniqueHybridPairs_length_le (xs : List (QuadForm × LinVec)) :
    (uniqueHybridPairs xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [uniqueHybridPairs]
  | cons x rest ih =>
    by_cases hx : x ∈ uniqueHybridPairs rest <;> simp [uniqueHybridPairs, hx] <;> omega

private theorem uniqueHybridPairs_nodup (xs : List (QuadForm × LinVec)) :
    (uniqueHybridPairs xs).Nodup := by
  induction xs with
  | nil => simp [uniqueHybridPairs]
  | cons x rest ih =>
    by_cases hx : x ∈ uniqueHybridPairs rest
    · simpa [uniqueHybridPairs, hx] using ih
    · simpa [uniqueHybridPairs, hx, List.nodup_cons] using ih

/-- The distinct quadratic and linear component pairs imported from above the
    threshold. A value written during the suffix is excluded from these imports. -/
noncomputable def cutQuadraticPairs (S : Nat) (mem : Mem) (suffix : List Inst) :
    List (QuadForm × LinVec) :=
  uniqueHybridPairs (collectSeg2Hyb S mem [] suffix)

theorem cutQuadraticPairs_nodup (S : Nat) (mem : Mem) (suffix : List Inst) :
    (cutQuadraticPairs S mem suffix).Nodup :=
  uniqueHybridPairs_nodup _

theorem cutQuadraticPairs_length_le (S : Nat) (mem : Mem) (suffix : List Inst) :
    (cutQuadraticPairs S mem suffix).length ≤ traceCount isQNonZero S mem suffix :=
  (uniqueHybridPairs_length_le _).trans (collectSeg2Hyb_len_le S suffix mem [])

''' + s[start:]
s = s.replace('''  induction xs with
  | nil => simp [uniqueHybridPairs]
  | cons y rest ih =>
    by_cases hy : y ∈ uniqueHybridPairs rest
    · have hrest := (mem_uniqueHybridPairs_aux ih hy)
      simp only [uniqueHybridPairs, if_pos hy, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun hxy => hxy ▸ hrest) id⟩
    · simp [uniqueHybridPairs, hy, ih]''','''  induction xs with
  | nil => simp [uniqueHybridPairs]
  | cons y rest ih =>
    by_cases hy : y ∈ uniqueHybridPairs rest
    · simp only [uniqueHybridPairs, if_pos hy, List.mem_cons]
      constructor
      · exact Or.inr ∘ ih.mp
      · intro h
        rcases h with rfl | hr
        · exact hy
        · exact ih.mpr hr
    · simp [uniqueHybridPairs, hy, ih]''')
s = s.replace('collectSeg2Hyb S mem_mid [] seg2', 'cutQuadraticPairs S mem_mid seg2')
idx = s.index(':= this seg2 mem_mid cost_mid written1 []')
first = s.index('(fun x hx => List.mem_append_right _ hx)', idx)
s = s[:first] + s[first:].replace(
    '(fun x hx => List.mem_append_right _ hx)',
    '(fun x hx => List.mem_append_right _ ((mem_uniqueHybridPairs _ _).mpr hx))', 1,
)
s = s.replace('have hcarry := collectSeg2Hyb_len_le S seg2 mem_mid []',
              'have hcarry := cutQuadraticPairs_length_le S mem_mid seg2')
p.write_text(s)

p = p.with_name('ResidentCut.lean')
s = p.read_text()
s = s.replace('collectSeg2Hyb S mem_mid [] (i :: tail)', 'cutQuadraticPairs S mem_mid (i :: tail)')
s = s.replace('collectSeg2Hyb S mem_mid [] seg2', 'cutQuadraticPairs S mem_mid seg2')
s = s.replace('collectSeg2Hyb 4 mid [] (i :: tail)', 'cutQuadraticPairs 4 mid (i :: tail)')
s = s.replace('have hcarry := collectSeg2Hyb_len_le S seg2 mem_mid []',
              'have hcarry := cutQuadraticPairs_length_le S mem_mid seg2')
s = s.replace('dsimp only [W2, Q2, g2, inGtS, initMem, written1]; omega',
              'dsimp only [W2, Q2, g2, inGtS, initMem, written1, seg2] at *; omega')
s = s.replace('charge only above-four quadratic\n    reads whose source has survived from before the cut.',
              'charge the distinct component pairs read\n    above four whose source has survived from before the cut.')
p.write_text(s)
