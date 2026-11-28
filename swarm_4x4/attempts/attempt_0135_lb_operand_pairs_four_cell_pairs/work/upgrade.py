from pathlib import Path

root = Path("candidate/lean/Matmul4x4/Proofs")
qr = root / "QuadraticReserve.lean"
s = qr.read_text()
pos = s.index("theorem scan (")
definition = """/-- Quadratic source reads of ADD/SUB operations with quadratic-zero output. -/
noncomputable def cancellationAt (threshold : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    match stepInst mem 0 inst with
    | none => 0
    | some (next, _) =>
      (match inst with
       | .add d _ _ | .sub d _ _ =>
         if ((memGet next d).map (fun v => decide (isQZero v))).getD false then
           readPredCount isQNonZero threshold mem (instSrcs inst) else 0
       | _ => 0) + cancellationAt threshold next rest

theorem cancellationAt_one (m : Mem) (ops : List Inst) :
    cancellationAt 1 m ops = cancellationReads m ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [cancellationAt, cancellationReads]
    cases stepInst m 0 i with
    | none => rfl
    | some mc => rcases mc with ⟨m', cost⟩; rw [ih]

theorem cancellationAt_mono {a b : Nat} (h : a ≤ b) (m : Mem) (ops : List Inst) :
    cancellationAt b m ops ≤ cancellationAt a m ops := by
  induction ops generalizing m with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    simp only [cancellationAt]
    cases stepInst m 0 i with
    | none => exact Nat.le_refl _
    | some mc =>
      rcases mc with ⟨m', cost⟩
      have ht := ih m'
      have hp := readPredCount_mono (P := isQNonZero) h m (instSrcs i)
      cases i <;> dsimp only [] <;> try split <;> omega

"""
base, body = s[:pos], s[pos:]
body = body.replace("theorem scan (", "theorem scan_zero (")
body = body.replace("cancellationReads", "cancellationAt")
body = body.replace("cancellationAt mem ops", "cancellationAt 0 mem ops")
body = body.replace("cancellationAt (List.zip", "cancellationAt 0 (List.zip")
body = body.replace("theorem reserve (", "theorem reserve_zero (")
body = body.replace(":= scan p.ops", ":= scan_zero p.ops")
body = '\n'.join(line for line in body.split('\n') if "have hmono := readPredCount_mono" not in line)
qr.write_text(base + definition + body)

cheap = root / 'CheapScan.lean'
s = cheap.read_text()
s = "import Matmul4x4.Proofs.QuadraticReserve\n" + s
s = s.replace("open Classical", "open Classical Matmul4x4.Proofs.QuadraticReserve", 1)
# Only the combined and Hall payment scans use the cancellation ledger.
pos = s.index("private theorem pairPayment")
base, body = s[:pos], s[pos:]
body = body.replace("readPredCount isQNonZero 1 m [s,t]", "readPredCount isQNonZero 0 m [s,t]")
body = body.replace(" + 2 * readPredCount", " + readPredCount")
p = body.index("    have hd : s ≠ t")
q = body.index("\nprivate theorem combinedScan", p)
body = body[:p] + """    simp [readPredCount, sumList, hm, hn, hs, ht, hv, hw, isQNonZero, b2n]
""" + body[q:]
body = body.replace("2 * cancellationReads m p.ops","cancellationAt 0 m p.ops")
body = body.replace("2 * cancellationReads m ops","cancellationAt 0 m ops")
body = body.replace("traceNonMulQZero 0 m ops + cancellationReads m ops)", "traceNonMulQZero 0 m ops) + cancellationAt 0 m ops")
body = body.replace("traceNonMulQZero 0 m p.ops + cancellationReads m p.ops)", "traceNonMulQZero 0 m p.ops) + cancellationAt 0 m p.ops")
body = body.replace("cancellationReads", "cancellationAt")
cheap.write_text(base + body)
