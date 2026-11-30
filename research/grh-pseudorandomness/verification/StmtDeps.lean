import GRHPseudo.MainTheorems.Unconditional
/-! Lists the non-Mathlib, non-core constants reachable from the *statements* of the headline
theorems (types, plus bodies of definitions; proofs of theorems are not followed). Used to size the
Mathlib-only Comparator challenge file. -/
open Lean Elab Command

def stmtClosure (env : Environment) (roots : List Name) : Array Name := Id.run do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for _ in [0:10000000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      out := out.push n
      let mut cs := ci.type.getUsedConstants.toList
      if !ci.isTheorem then
        if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants.toList
      todo := cs ++ todo
  return out

elab "#stmtdeps" ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.toList.mapM fun i => liftCoreM <| realizeGlobalConstNoOverload i
  let mut lines : Array String := #[]
  for n in stmtClosure env roots do
    let some m := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[m.toNat]!
    let r := mod.getRoot
    unless [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq].contains r do
      lines := lines.push s!"{n}  [{mod}]"
  logInfo (String.intercalate "\n" lines.toList)

#stmtdeps GRHPseudo.Main.bias_le_half_of_le_two_pow_64 GRHPseudo.Main.bias_le_half_of_le_two_pow_64_convSq
