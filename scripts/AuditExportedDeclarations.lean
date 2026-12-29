import RamseySpace
import Lean.Util.CollectAxioms

/-! Audit by originating module, not by namespace or a manually selected list.
This also covers generated declarations visible in the loaded environment.
It does not replace a clean build or audit unimported modules. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let roots := [`RamseySpace]
  let mut counts : Std.HashMap Name Nat := {}
  let mut failures : Nat := 0
  for (name, idx) in env.const2ModIdx.toList do
    let mod := modules[idx.toNat]!
    if let some root := roots.find? (fun root => root.isPrefixOf mod) then
      counts := counts.insert root (counts[root]?.getD 0 + 1)
      let axioms ← collectAxioms name
      let bad := axioms.filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
      unless bad.isEmpty do
        logError m!"{mod}: {name} has unexpected axioms {bad}"
        failures := failures + 1
      if let some info := env.find? name then
        if info.isUnsafe then
          logError m!"{mod}: unsafe declaration {name}"
          failures := failures + 1
  for root in roots do
    let count := counts[root]?.getD 0
    if count == 0 then
      throwError "No imported declarations found for {root}"
    logInfo m!"AUDITED {root}: {count} imported declarations"
  if failures != 0 then
    throwError "{failures} declaration audit failures"
