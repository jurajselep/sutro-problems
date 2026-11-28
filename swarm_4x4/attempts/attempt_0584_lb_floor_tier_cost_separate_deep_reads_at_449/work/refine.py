from pathlib import Path
root=Path(__file__).resolve().parent.parent/'candidate/lean/Matmul4x4/Proofs'
def read(n):return (root/(n+'.lean')).read_text()
def write(n,s):(root/(n+'.lean')).write_text(s)
def sig(s,name):
    start=s.index('theorem '+name+' (')
    return s[start:s.index(' := by',start)]
def wrapper(s,name,statement,body):
    at=s.index('\nend Matmul4x4.Proofs.')
    return s[:at]+'\n'+statement+' := by\n'+body+'\n'+s[at:]
name='Cap448FamilyProgram';s=read(name);decl=sig(s,'program_families_with_supply')
at=s.index('/-- Every program at cost at most 448')
pre='''/-- The unreserved operand and exit reads in the four cheapest tiers. -/
def shallow (p : Program) : Nat :=
  opsReadsAbove 0 p + opsReadsAbove 1 p + opsReadsAbove 4 p +
    exitReadsAbove 4 p + opsReadsAbove 9 p + exitReadsAbove 9 p

theorem shallow_of_cost (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    shallow p≤387 := by
  obtain ⟨hlen,hpos,hnd,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨nout,outpos,outnd⟩ := noDup_outputs_of_valid col
  have full := cost_ge_tier_sum p (runOps_srcs_pos p.ops run) outpos
  have e0 := countGt_ge_sub 0 p.outputs outpos outnd
  have e1 := countGt_ge_sub 1 p.outputs outpos outnd
  have b16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run col
  have b25 := RankLossResult.rank_loss_reads p hv 25
  unfold shallow
  unfold exitReadsAbove at full b16 b25 ⊢
  omega

'''
s=s[:at]+pre+s[at:]
s=s.replace(decl,decl.replace('program_families_with_supply','families_of_shallow').replace('(cost : p.cost ≤ 448)','(budget : shallow p ≤ 387)').replace('(freq.length = 0 → ResidualSupply','(p.cost≤448 → freq.length = 0 → ResidualSupply'))
s=s.replace('    unfold opsReadsAbove at hcw9 hcw16 hspill25 htier ⊢','    unfold shallow at budget\n    unfold opsReadsAbove at budget hcw9 hcw16 hspill25 htier ⊢',1)
s=s.replace('  · intro zero\n    dsimp only [ResidualSupply]', '  · intro cost zero\n    dsimp only [ResidualSupply]')
at=s.index('theorem program_families (')
s=s[:at]+decl+''' := by
  obtain ⟨f,nd,degree,family,kept,supply⟩ := families_of_shallow p hv (shallow_of_cost p hv cost)
  exact ⟨f,nd,degree,family,kept,supply cost⟩

'''+s[at:]
write(name,s)
name='Cap448FamilyGraph';s=read(name)
decl1=sig(s,'graph_on_rows');decl2=sig(s,'program_graph')
for old,new,decl in [('graph_on_rows','shallow_graph_on_rows',decl1),('program_graph','shallow_program_graph',decl2)]:
    s=s.replace(decl,decl.replace(old,new).replace('(cost : p.cost≤448)','(budget : Cap448FamilyProgram.shallow p≤387)').replace('(c = 0 → Cap448FamilyProgram.ResidualSupply','(p.cost≤448 → c = 0 → Cap448FamilyProgram.ResidualSupply'))
s=s.replace('Cap448FamilyProgram.program_families_with_supply p hv cost','Cap448FamilyProgram.families_of_shallow p hv budget').replace('graph_on_rows p hv cost rs hp','shallow_graph_on_rows p hv budget rs hp')
s=wrapper(s,'graph_on_rows',decl1,'''  obtain ⟨ks,c,nd,cover,used,counts,family,kept,supply⟩ :=
    shallow_graph_on_rows p hv (Cap448FamilyProgram.shallow_of_cost p hv cost) rs hp
  exact ⟨ks,c,nd,cover,used,counts,family,kept,supply cost⟩''')
s=wrapper(s,'program_graph',decl2,'''  obtain ⟨rs,ks,c,hp,nd,he,cover,used,counts,family,kept,supply⟩ :=
    shallow_program_graph p hv (Cap448FamilyProgram.shallow_of_cost p hv cost)
  exact ⟨rs,ks,c,hp,nd,he,cover,used,counts,family,kept,supply cost⟩''')
write(name,s)
name='Cap448Physical';s=read(name);decl=sig(s,'physical_profiles')
s=s.replace(decl,decl.replace('physical_profiles','shallow_profiles').replace('(cost : p.cost≤448)','(budget : Cap448FamilyProgram.shallow p≤387)').replace('(c = 0 → Cap448FamilyProgram.ResidualSupply','(p.cost≤448 → c = 0 → Cap448FamilyProgram.ResidualSupply'))
s=s.replace('Cap448FamilyGraph.program_graph p hv cost','Cap448FamilyGraph.shallow_program_graph p hv budget')
at=s.index('#print axioms physical_profiles')
s=s[:at]+decl+''' := by
  obtain ⟨rs,ks,c,hp,nd,he,cover,used,hc,prof,supply⟩ :=
    shallow_profiles p hv (Cap448FamilyProgram.shallow_of_cost p hv cost)
  exact ⟨rs,ks,c,hp,nd,he,cover,used,hc,prof,supply cost⟩

'''+s[at:]
write(name,s)
name='PhysicalEndpointCensus';s=read(name);decl=sig(s,'of_program')
s=s.replace(decl,decl.replace('of_program','of_shallow').replace('(cap : p.cost≤448)','(budget : Cap448FamilyProgram.shallow p≤387)')).replace('Cap448Physical.physical_profiles p valid cap','Cap448Physical.shallow_profiles p valid budget')
at=s.index('theorem cost_ge_449_of_exclusion')
s=s[:at]+decl+''' :=
  of_shallow p valid (Cap448FamilyProgram.shallow_of_cost p valid cap)

'''+s[at:]
write(name,s)
