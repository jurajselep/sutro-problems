"""Emit a Lean statement and direct arithmetic proof for each exact family."""
from pathlib import Path
import exact
import json

ROOT = Path(__file__).resolve().parents[1]
CANDIDATE = ROOT / 'candidate/lean/Matmul4x4/Proofs/Cap448Signatures.lean'
rows = json.loads((ROOT / 'work/witnesses.json').read_text())

def format_rows(product):
    return '\n  ∨ '.join(' ∧ '.join(f'{name} = {value}' for name,value in
        zip(exact.NAMES,row['row']) if name not in ('c','p'))
        for row in rows if row['family'][0]==product) or 'False'

def output(p,v):
    return f'''/-- Complete read signatures conditional on the exact endpoint family ({p}, 0, {v}). -/
theorem family{p} (n0 n1 n4 m4 q4 t0 q1 e4 r9 r16 r25 d : Nat)
    (touch1 : 31 ≤ n1) (touch4 : 28 ≤ n4)
    (cut : 93 ≤ 3*n4+m4+3*q4) (exit4 : 12 ≤ e4) (spill4 : 13 ≤ e4+q4)
    (cut9 : 34 ≤ r9) (cut16 : 20 ≤ r16) (cut25 : 10 ≤ r25)
    (reserve0 : n0+{3*p+32}+d ≤ t0) (reserve1 : {p+32}+2*d ≤ 2*q1)
    (cost : n1+n4+m4+q4+t0+q1+e4+r9+r16+r25+{p+31} ≤ 448)
    (hall4 : {268-4*p} ≤ 2*n0+2*m4+2*d)
    (hall9 : {320-4*p} ≤ 2*n0+2*r9+2*d)
    (copy4 : {332-2*p} ≤ n0+2*m4+t0) (copy9 : {384-2*p} ≤ n0+2*r9+t0)
    (cover4 : {v} ≤ n1+m4+d+4) (cover9 : {v+22} ≤ n1+r9+d)
    (both4 : {2*v} ≤ n0+m4+2*d+36) (both9 : {2*v} ≤ n0+r9+2*d+10)
    (endpointHall9 : {32+v+122+44-2*p} ≤ 2*(n0+r9+d))
    (bands : {163-2*p}+n4 ≤ n1+r9+n0+d)
    (overlap : q4 ≤ 2 → 96 ≤ 3*n4+m4+q4+2*(q4-1))
    (finals : q4 ≤ 2 → TwoFinalCuts.loss q4 ≤ n4+m4)
    (create4 : {272-2*p} ≤ m4+t0)
    (create9 : {298-2*p} ≤ t0+r9)
    (create4alt : {273-2*p} ≤ m4+t0 ∨ {244-4*p-36} ≤ n0+m4)
    (create9alt : {299-2*p} ≤ t0+r9 ∨ {244-4*p-10} ≤ n0+r9) :
  {format_rows(p)} := by
  rcases create4alt with alt4 | alt4 <;> rcases create9alt with alt9 | alt9
  all_goals
    by_cases case0 : q4=0
    · have a := overlap (by omega)
      have b := finals (by omega)
      simp [TwoFinalCuts.loss,case0] at a b
      omega
    · by_cases case1 : q4=1
      · have a := overlap (by omega)
        have b := finals (by omega)
        simp [TwoFinalCuts.loss,case1] at a b
        omega
      · by_cases case2 : q4=2
        · have a := overlap (by omega)
          have b := finals (by omega)
          simp [TwoFinalCuts.loss,case2] at a b
          omega
        · have : 3 ≤ q4 := by omega
          omega

'''

CANDIDATE.write_text('''import Matmul4x4.Proofs.TwoFinalCuts

namespace Matmul4x4.Proofs.Cap448Signatures

set_option maxHeartbeats 2000000

'''+''.join(output(p,v) for p,v in ((36,51),(37,48),(38,46)))+
'end Matmul4x4.Proofs.Cap448Signatures\n')
