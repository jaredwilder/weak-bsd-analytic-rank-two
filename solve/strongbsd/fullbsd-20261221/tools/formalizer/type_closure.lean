-- type_closure.lean: the TYPES channel of offense_ground.py. Prints const<TAB>module for every OpenAI constant the
-- cited theorems' types mention, unfolded 3 definitions deep. Run on the Lean box: lake env lean type_closure.lean,
-- then: grep ^TC out | cut -f3,4 > type_closure.tsv  and pass --ground-types type_closure.tsv (or FF_GROUND_TYPES).
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndCurvePeriods
open Lean Elab Command

partial def tyClosure (env : Environment) (front : List Name) (depth : Nat) (seen : NameSet) : NameSet := Id.run do
  if depth = 0 then return seen
  let mut s := seen
  let mut nxt : List Name := []
  for n in front do
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut cs := ci.type.getUsedConstants.toList
      if let some v := ci.value? then
        if !ci.isTheorem then cs := cs ++ v.getUsedConstants.toList
      for c in cs do
        if (`OAI).isPrefixOf c && !s.contains c then
          s := s.insert c
          nxt := c :: nxt
  return tyClosure env nxt (depth - 1) s

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [`OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled,
               `OAI.NumberTheory.RankCircuits.LT.modularity] do
    let s := tyClosure env [root] 3 {}
    for c in s.toList do
      let m := match env.getModuleIdxFor? c with
        | some i => (env.header.moduleNames[i.toNat]!).toString
        | none => "?"
      IO.println s!"TC\t{root}\t{c}\t{m}"
