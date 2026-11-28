from pathlib import Path
base=Path('candidate/lean/Matmul4x4/Proofs')
p=base/'LoomisWhitney.lean'
s=p.read_text()
a=s.index('theorem seg2_hybrid_span_with_scratch')
b=s.index('theorem seg2_hybrid_span (',a)
x=s[a:b]
x=x.replace('let Q2 := traceCount isQNonZero S mem_mid seg2','let Q2 := (collectSeg2Hyb S mem_mid [] seg2).length')
x=x.replace('have hH_le : H ≤ S + traceCount isQNonZero S mem_mid seg2 := by','have hH_le : H ≤ S + (collectSeg2Hyb S mem_mid [] seg2).length := by')
x=x.replace('    have h2 := collectSeg2Hyb_len_le S seg2 mem_mid []\n','')
s=s[:a]+x+s[b:]
s=s.replace('  exact ⟨q, gs, qs, hq, hqs, hgs, fun a v hv ha => hspan a v hv (Or.inr ha)⟩','''  have hb := collectSeg2Hyb_len_le S seg2 mem_mid []
  exact ⟨q, gs, qs, by omega, hqs, by omega, fun a v hv ha => hspan a v hv (Or.inr ha)⟩''')
p.write_text(s)
p=base/'ResidentCut.lean'
s=p.read_text()
a=s.index('private theorem overlap (')
b=s.index('private theorem overlap_counts',a)
x=s[a:b]
x=x.replace('Q2 = traceCount isQNonZero S mid (i :: tail)', 'Q2 = (collectSeg2Hyb S mid [] (i :: tail)).length')
x=x.replace('Q2 ≤ traceCount isQNonZero S initMem p.ops', 'Q2 ≤ traceCount isQNonZero S mid (i :: tail)')
x=x.replace('let Q2 := traceCount isQNonZero S mem_mid seg2','let Q2 := (collectSeg2Hyb S mem_mid [] seg2).length')
a1=x.index('  have hQ2_le')
a2=x.index('  have hwr_nm_le',a1)
x=x[:a1]+'''  have hQ2_le : Q2 ≤ traceCount isQNonZero S mem_mid seg2 :=
    collectSeg2Hyb_len_le S seg2 mem_mid []
'''+x[a2:]
s=s[:a]+x+s[b:]
a=s.index('theorem overlap_suffix')
b=s.index('/-- A suffix with exactly',a)
x=s[a:b]
x=x.replace('(1 ≤ r → 96 ≤ arrivals + (q - 1)) := by','''(1 ≤ r → 96 ≤ arrivals + (q - 1)) ∧
      ((collectSeg2Hyb 4 mid [] (i :: tail)).length = 0 → 96 ≤ arrivals) := by''')
x=x.replace('  refine ⟨pre,i,tail,mid,cost,hops,h6,h7,hpre,hQ,?_,?_,?_,?_,?_,?_⟩','''  have hr_run : runOps (List.zip p.inputs (symbolicInputs 4)) 0 (pre ++ i :: tail) =
      some (f,cf) := hops ▸ hr
  obtain ⟨m,c,hm,hs⟩ := runOps_append pre (i :: tail) hr_run
  rw [hpre] at hm
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj hm))
  have htotal := traceCount_append isQNonZero 4 pre (i :: tail) hpre hs
  rw [← hops] at htotal
  have hqle : traceCount isQNonZero 4 mid (i :: tail) ≤
      traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by omega
  refine ⟨pre,i,tail,mid,cost,hops,h6,h7,hpre,hqle,?_,?_,?_,?_,?_,?_,?_⟩''')
x=x.replace('  case refine_6 =>','''  case refine_7 =>
    intro hn
    have hmono := minDim_mono (show 10 - e ≤ 10 +
        (residentCheapIdxs 4 p.outputs (i :: tail)).length - e by omega)
    have h := overlap_counts W1 W2 _ e h1 he (by omega) (by omega)
    omega
  case refine_6 =>''')
x=x.replace('    intro hq hr','    intro hq hr\n    have hQsmall : (collectSeg2Hyb 4 mid [] (i :: tail)).length ≤ 1 := by omega')
s=s[:a]+x+s[b:]
s=s.replace('hqle,hcut,_,_,_,_,hresident⟩','hqle,hcut,_,_,_,_,hresident,hexternal⟩')
s=s.replace('_,_,_,_,_,hQ,ht,_,_,_,_,_⟩','_,_,_,_,_,hQ,ht,_,_,_,_,_,_⟩')
p.write_text(s)
