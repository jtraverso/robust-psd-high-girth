import PSDHighGirth
import Lean.Util.CollectAxioms
import Lean.PrivateName

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let watched : List Name := [`PSDHighGirth, `OAI, `MatchingPolytope, `PSDEdmonds]
  let mut declarations : Nat := 0
  let mut proofs : Nat := 0
  for (name, info) in env.constants.toList do
    if watched.any (·.isPrefixOf (privateToUserName name)) then
      if info.isUnsafe then
        throwError "UNSAFE-FAIL {name}"
      let axioms ← collectAxioms name
      let bad := axioms.filter fun a =>
        a != `propext && a != `Classical.choice && a != `Quot.sound
      if !bad.isEmpty then
        throwError "AXIOM-FAIL {name}: {bad}"
      declarations := declarations + 1
      if info.isTheorem then
        logInfo m!"AXIOM-PASS {name}: {axioms}"
        proofs := proofs + 1
  logInfo m!"AUDIT-COMPLETE: {declarations} declarations, {proofs} theorem declarations; only propext, Classical.choice, Quot.sound allowed; private declarations included"
