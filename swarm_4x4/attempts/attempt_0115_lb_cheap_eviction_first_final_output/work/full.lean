
/-- Summing the per-instruction charge across a suffix gives an additional
    chronology constraint for any row in which all four cheap outputs are final. -/
theorem suffix_final_charge {old last : State} {events : List Event}
    (hp : Path old events last) (hfull : ∀ i, old i = .final) :
    (events.filter Event.final).length ≤
      (events.map (fun e => (e.sources.filter (· == Source.expensive true)).length)).sum := by
  induction hp with
  | nil => simp
  | @cons old mid last e tail hs hp ih =>
    have hm (i : Fin 4) : mid i = .final := by
      have hn : e.dst ≠ some i := fun hd => hs.evict i hd (hfull i)
      rw [hs.write i, if_neg hn, hfull i]
    have ht := ih hm
    cases hf : e.final with
    | false => simp [hf]; omega
    | true =>
      have hmem : Source.expensive true ∈ e.sources :=
        final_after_full (hf ▸ hs) hfull
      have hpos : 0 < (e.sources.filter (· == Source.expensive true)).length := by
        apply List.length_pos_of_mem (a := Source.expensive true)
        exact List.mem_filter.mpr ⟨hmem, by simp⟩
      simp [hf]
      omega
