from pathlib import Path
import re
work=Path(__file__).resolve().parent
proofs=work.parent/'candidate/lean/Matmul4x4/Proofs'
pc=proofs/'PhysicalEndpointCensus.lean'
parent=next(work.parents[1].glob("attempt_0587*/candidate/lean/Matmul4x4/Proofs"))
s=(parent/'PhysicalEndpointCensus.lean').read_text().replace("open GlobalEndpointBudget MatchingEndpoints","open GlobalEndpointBudget MatchingEndpoints Classical")
start=s.index('/-- Every valid program at cost 448')
body=s.index('  let vs :=',start)
end=s.index('theorem of_program',body)
old=s[start:body]
helper='''/-- These four profiles are obstructed by the tagged graph itself, independently
of any bound on the program's cost. -/
theorem of_profile (rs : List Row) (ks : List LinVec) (c : Nat) (nd : ks.Nodup)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<ContractedEndpointBudget.degree rs k)
    (profile : (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
      (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ Cap448Physical.joinedProfiles) :
    ∃ products vertices, Admissible products vertices := by
  classical
'''
pc.write_text(s[:start]+helper+s[body:end]+old+'  exact of_profile rs ks c nd forms cover used profile\n\n'+s[end:])
prog=(proofs/'Cap448FamilyProgram.lean').read_text()
sig=(proofs/'Cap448FamilyCounts.lean').read_text().split('theorem classify ',1)[1].split('    : Family',1)[0]
rows=re.findall(r'^    \((\w+) : (.*)\)$',sig,re.M)
cons=[expr.replace('≤ 387','≤ limit') for _,expr in rows]+['480+5*clean ≤ 4*vertices+8*prod','(prod≤38 ∨ 4*prod < 152+3*clean+(clean+3)/4) → 485+5*clean≤4*vertices+8*prod','32+2*vertices+mix ≤ clean+2*(4+m₄+n₀+(2^mix-1))','32+2*vertices+mix ≤ clean+2*(4+m₄+n₀+d)']
hdr='''import Matmul4x4.Proofs.Floor449Tiers

namespace Matmul4x4.Proofs.Floor449Census
open Classical Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse Cap448FamilyProgram

/-- Exact premises of the tier and mixed-arrival projection. Each counter
in the program theorem below belongs to the same physical read trace. -/
structure Counts (limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix : Nat) : Prop where
'''
fields=[k for k,_ in rows]+['clean_floor','clean_strong','mask','raw']
hdr+=''.join(f'  {k} : {v}\n' for k,v in zip(fields,cons))
hdr+='''
theorem program_counts (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e∈freq, 4≤(ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      ∃ clean, Counts (shallow p) freq.length (traceNonMulQZero 0 m p.ops)
        (traceNonMulQZero 1 m p.ops) (traceNonMulQZero 4 m p.ops)
        (traceMulQZero 4 m p.ops) (traceCount isQNonZero 4 m p.ops)
        (opsReadsAbove 0 p) ws.length (traceCount isQNonZero 1 m p.ops)
        (exitReadsAbove 4 p) (opsReadsAbove 9 p + exitReadsAbove 9 p)
        (cancellationReads m p.ops) (SmallProductTierCovers.incidence freq.length ws.length)
        ((freq.length+3)/4) (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd)
        clean (MixedSupply.mixed m p.ops) := by
'''
copy=prog[prog.index('  dsimp only\n',prog.index('theorem families_of_shallow')):prog.index('  refine ⟨frequent,hnd,hfreq,?_,?_,?_⟩')]
copy=copy.replace('r₉ ≤ 387','r₉ ≤ shallow p').replace('    unfold shallow at budget','    unfold shallow')
copy+='  obtain ⟨clean,cl,vis,mask,raw⟩ := MixedSupply.program_budget 4 p hv\n'
args=prog.split('  · apply Cap448FamilyCounts.classify ',1)[1].split('    · exact htouched',1)[0].strip()
copy=copy.replace("at budget hcw9","at hcw9")
copy+='  refine ⟨frequent,hnd,hfreq,clean,?_⟩\n  change Counts (shallow p) '+args+' clean (MixedSupply.mixed initMem p.ops)\n  constructor\n' 
pieces=prog[prog.index('    · exact htouched 1'):prog.index('  · obtain ⟨clean, _, vis, mask, raw⟩')]
copy+='\n'.join(line[2:] if line.startswith('  ') else line for line in pieces.splitlines())+'\n'
copy+='  · exact cl\n  · exact vis\n  · exact mask\n  · exact raw\n'
end='''
open CharacterRows CharacterIntersection TaggedAdjacency
/-- The cap-448 profiles are impossible at any cost for any exact tagged
graph with a covering list of used endpoint directions. -/
theorem exclude_old (rs : List Row) (ks : List LinVec) (c : Nat) (nd : ks.Nodup)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<ContractedEndpointBudget.degree rs k) :
    (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
      (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∉ Cap448Physical.joinedProfiles := by
  intro hm
  obtain ⟨n,vs,ad⟩ := PhysicalEndpointCensus.of_profile rs ks c nd forms cover used hm
  obtain ⟨rfl,len,nh,nn⟩ := FourMaskOutcome.only_five n vs ad
  exact FiveOccupancyParity.no_five vs ad len nh nn

#print axioms program_counts
#print axioms exclude_old
end Matmul4x4.Proofs.Floor449Census
'''
(proofs/'Floor449Census.lean').write_text(hdr+copy+end)
