from pathlib import Path
import glob
f = Path("candidate/lean/Matmul4x4/Proofs/CheapScan.lean")
s = f.read_text()
base = Path(glob.glob("../../snapshots/snap_0100*/lean/Matmul4x4/Proofs/CheapScan.lean")[0]).read_text()
old = base[base.index('private theorem pairPayment'):base.index('private theorem combinedScan')]
p = s.index('private theorem pairPayment')
q = s.index('private theorem combinedScan')
new = s[p:q].replace('pairPayment', 'pairPaymentZero').replace('    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))\n','').replace(' (hne : lOfPoly z ≠ vZero)', '').replace('isQNonZero, b2n]', 'isQNonZero, isQZero, b2n]')
s = s[:p] + old + new + """
private theorem pairPaymentAt (r : Nat) (hr : r ≤ 1) {m : Mem} {s t : Nat} {v w z : Poly}
    (hs : 0 < s) (ht : 0 < t) (hm : memGet m s = some v) (hn : memGet m t = some w)
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w))
    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hz : isQZero z) (hne : lOfPoly z ≠ vZero) :
    2 ≤ readPredCount isQZero 0 m [s,t] + (r+1) * readPredCount isQNonZero r m [s,t] := by
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl
  · simpa only [Nat.zero_add, Nat.one_mul] using pairPaymentZero hs ht hm hn hq hz
  · exact pairPayment hs ht hm hn hq hl hz hne

""" + s[q:]
p = s.index('private theorem combinedScan')
base, s = s[:p], s[p:]
s = s.replace('combinedScan (S : Nat)', 'combinedScan (S r : Nat) (hrTier : r ≤ 1)')
s = s.replace('hallScan (S : Nat)', 'hallScan (S r : Nat) (hrTier : r ≤ 1)')
s = s.replace('cancellationAt 0', '(r+1) * cancellationAt r')
s = s.replace('cancellationAt,', 'cancellationAt, Nat.mul_add, Nat.mul_zero,').replace('cancellationAt]', 'cancellationAt, Nat.mul_add, Nat.mul_zero]')
s = s.replace('have hpay := pairPayment ', 'have hpay := pairPaymentAt r hrTier ')
s = s.replace('theorem combined_cover (S : Nat)', 'theorem combined_cover_at (S r : Nat) (hrTier : r ≤ 1)')
s = s.replace('theorem hall_cover (S : Nat)', 'theorem hall_cover_at (S r : Nat) (hrTier : r ≤ 1)')
s = s.replace('combinedScan S p.ops', 'combinedScan S r hrTier p.ops')
s = s.replace('hallScan S p.ops', 'hallScan S r hrTier p.ops')
s = s.replace('theorem hall_bound (p : Program)', 'theorem hall_bound_at (r : Nat) (hrTier : r ≤ 1) (p : Program)')
s = s.replace(':= hall_cover 4 p hr', ':= hall_cover_at 4 r hrTier p hr')
# Keep the old public statements as corollaries of the parameterized scans.
for name, call in [
    ('combined_cover', 'combined_cover_at S 1 (by decide) p hr'),
    ('hall_cover', 'hall_cover_at S 1 (by decide) p hr'),
    ('hall_bound', 'hall_bound_at 1 (by decide) p hin hr hc'),
]:
    start = Path(__file__).name  # placeholder unused
    original = Path(glob.glob("../../snapshots/snap_0100*/lean/Matmul4x4/Proofs/CheapScan.lean")[0]).read_text()
    a = original.index(f'theorem {name} ')
    b = original.index(' := by', a) + len(' := by')
    sig = original[a:b]
    # The Hall API originally placed cancellation inside the factor of two.
    if name == 'combined_cover':
        proof = f'\n  simpa only [cancellationAt_one] using {call}\n'
    elif name == 'hall_cover':
        proof = f"""\n  obtain ⟨cc, hmem, hcost⟩ := {call}
  exact ⟨cc, hmem, by rw [cancellationAt_one] at hcost; omega⟩
"""
    else:
        proof = f"""\n  have h := {call}
  dsimp only at h ⊢
  rw [cancellationAt_one] at h
  omega
"""
    s = s.replace("end Matmul4x4.Proofs.CheapScan", sig + proof + "\nend Matmul4x4.Proofs.CheapScan")
f.write_text(base+s)
