from pathlib import Path
p = Path('candidate/lean/Matmul4x4/Proofs/ResidentCut.lean')
s=p.read_text()
at=s.index('/-- The tight one-read')
s=s[:at]+Path('work/source.lean').read_text()+s[at:]
s=s.replace('''isQNonZero v ∧ a ∉ beforeReader.map instDst) ∧''','''isQNonZero v ∧ a ∉ beforeReader.map instDst ∧ a ∉ p.outputs) ∧''',1)
a=s.index('    exact ⟨b,reader,t,m,c,hsite')
b=s.index('\n/-- A single expensive',a)
s=s[:a]+'''    have hpermanent := expensive_outputs_resident_after_reader p hc he4
      (runOps_join hpre hb) ht hpre0 hreads.symm hcount
    obtain ⟨a,v,hasrc,ha4,hav,haq,han⟩ := hbefore
    have hanout : a ∉ p.outputs := by
      intro ham
      have hnotDst := hpermanent a ham ha4
      have hnSeg : a ∉ (seventh :: tail).map instDst := by
        rw [hsite, List.map_append]
        exact fun h => (List.mem_append.mp h).elim han hnotDst
      obtain ⟨j,hj,haddr⟩ := exists_nthDef_of_mem 0 p.outputs ham
      let idx : Fin 16 := ⟨j,by omega⟩
      have hvalue := (collectOutputs_props p.outputs hc).2.2 j hj
      rw [haddr, runOps_not_dst_eq (reader :: t) ht hnotDst, hav] at hvalue
      have hv : v = nthDef [] (expectedMatmulOutputs 4) idx.val :=
        Option.some.inj hvalue
      have hmem := external_source_mem b reader t [] hb hasrc ha4 hav haq
        (by simpa using han)
      rw [← hsite, hv] at hmem
      have hh := hextra (by omega) idx (by simpa [idx,haddr] using ha4)
        (by simpa [idx,haddr] using hnSeg) hmem
      omega
    exact ⟨b,reader,t,m,c,hsite,hb,hb0,hcount,hpermanent,
      ⟨a,v,hasrc,ha4,hav,haq,han,hanout⟩,
      unique_quadratic_reader_fills_cheap p hc he4 (runOps_join hpre hb) ht hpre0
        hreads.symm hcount⟩
''' + s[b:]
p.write_text(s)
