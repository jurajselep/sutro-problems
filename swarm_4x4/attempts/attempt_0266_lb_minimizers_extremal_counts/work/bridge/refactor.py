from pathlib import Path
root = Path(__file__).parent / "src/Matmul4x4/Proofs"
path = root / "DependencyPaths.lean"
s = path.read_text()
start = s.index('/-- A suffix with a certificate')
end = s.index('private def aCoord', start)
block = s[start:end]
signature, proof = block.split(' := by\n', 1)
width = signature[signature.index('theorem '):].replace(
    'certified_suffix_reads (p : Program) (post : List Inst) (S n : Nat)',
    'certified_suffix_width (p : Program) (post : List Inst) (n : Nat)').replace(
    '    (hout : ∀ a ∈ p.outputs, a ≥ 1)\n', '').replace(
    'n - (S + seeds.length) ≤ countGt S (allSrcs post) + exitReadsAbove S p',
    'n ≤ (liveTau post p.outputs).length + seeds.length')
width_proof = proof.replace('  have hcharge := suffix_exit_reads_ge S p post hr hout\n', '')
read_proof = '''  have hdim := certified_suffix_width p post n project hadd hsub seeds hr hgate
    witnesses hlen hpiv hcert
  have hcharge := suffix_exit_reads_ge S p post hr hout
  omega


'''
s = s[:start] + '/-- The projected ports fit in the live cut cells and the given seeds. -/\n' + width + ' := by\n' + width_proof + signature + ' := by\n' + read_proof + s[end:]
path.write_text(s)
path = root / "RankLossResult.lean"
s = path.read_text()
start = s.index('/-- The rank-loss cut')
end = s.index('/-- At the last boundary', start)
signature, proof = s[start:end].split(' := by\n', 1)
width = signature[signature.index('theorem '):].replace(
    'rank_loss_suffix_reads (p : Program) (S : Nat)', 'rank_loss_suffix_width (p : Program)').replace(
    '35 - S ≤ countGt S (allSrcs (i :: tail)) + exitReadsAbove S p',
    '35 ≤ (liveTau (i :: tail) p.outputs).length')
width_proof = proof.replace('  have hout := (collectOutputs_props p.outputs hcol).2.1\n','').replace(
    'certified_suffix_reads p (i :: tail) S 36 proj', 'certified_suffix_width p (i :: tail) 36 proj').replace(
    'seeds hrpost hout hg witnesses', 'seeds hrpost hg witnesses')
read_proof = '''  have hwidth := rank_loss_suffix_width p i tail hs ht hcol hd hfull hmiss
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hcharge := suffix_exit_reads_ge S p (i :: tail) hrpost
    (collectOutputs_props p.outputs hcol).2.1
  omega

'''
s = s[:start] + '/-- The rank-loss boundary has at least 35 live addresses. -/\n' + width + ' := by\n' + width_proof + signature + ' := by\n' + read_proof + s[end:]
path.write_text(s)
