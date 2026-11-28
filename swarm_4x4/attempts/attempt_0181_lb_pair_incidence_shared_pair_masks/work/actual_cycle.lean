private theorem not_xor_eq (a b : Bool) : !(bxor a b) = (a == b) := by
  cases a <;> cases b <;> rfl

/-- Three nonzero pencil characters select the two consecutive pairs of slots
    of a four-cycle in full or skip each pair in full. -/
theorem four_cycle_slot_pairing (a b c d : Tagged) :
    3 ≤ (nonzeroCharacters.filter fun f =>
      (charBit f (restrictedTag a.tag) == charBit f (restrictedTag b.tag)) &&
      (charBit f (restrictedTag c.tag) == charBit f (restrictedTag d.tag))).length := by
  simpa only [charBit_xor, not_xor_eq] using
    cycle4_paired_character_count ((restrictedTag a.tag).xor (restrictedTag b.tag))
      ((restrictedTag c.tag).xor (restrictedTag d.tag))

