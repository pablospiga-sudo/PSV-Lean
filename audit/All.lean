import GS
import PSV
import Lean

open Lean

/- Audit all imported declarations from both project libraries. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for lib in [`GS, `PSV] do
    let mut total : Nat := 0
    let mut count : Nat := 0
    let mut thms : Nat := 0
    let mut seen : NameSet := {}
    for mod in env.header.modules, data in env.header.moduleData do
      if lib.isPrefixOf mod.module then
        count := count + 1
        for info in data.constants do
          total := total + 1
          if info.isTheorem then thms := thms + 1
          for ax in ← collectAxioms info.name do
            unless allowed.contains ax do
              throwError "Unexpected axiom {ax} in {info.name} in {mod.module}"
            seen := seen.insert ax
    if thms == 0 then throwError "No theorems found in {lib}"
    logInfo m!"{lib}  {count} modules, {total} declarations, {thms} theorem declarations. Axioms {seen.toArray.qsort Name.lt}"
