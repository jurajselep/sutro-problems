import Matmul4x4.LowerBound
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let origin := fun (n : Name) => (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!
  let localName := fun (n : Name) => ((origin n).getD .anonymous).getRoot == `Matmul4x4
  let mut used : NameSet := {}
  let mut pending := [`Matmul4x4.LowerBound.matmul_4x4_lower_bound]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if used.contains n || !localName n then continue
    used := used.insert n
    if let some value := env.find? n then
      for dep in value.getUsedConstantsAsSet do pending := dep :: pending
  let handle ← IO.FS.Handle.mk "/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0663_lb_compact_450_eliminate_prior_proof_families_from_new_component_theorem/work/declarations.tsv" .write
  for (n, _) in env.constants.toList do
    if !localName n then continue
    let some range ← findDeclarationRanges? n | continue
    let r := range.range
    handle.putStrLn s!"{(origin n).get!}\t{n}\t{r.pos.line}\t{r.endPos.line}\t{used.contains n}"
  logInfo m!"Local kernel dependency closure contains {used.size} declarations"
