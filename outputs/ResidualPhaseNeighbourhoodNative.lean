import ResidualPhaseNeighbourhood

/-! Compile and evaluate represented neighbourhoods on binary-encoded names. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Rectangle (Cut Pair encCut encNames)

abbrev encPairCNF := encPair encCNF encCNF
abbrev encPairs := encList encPairCNF
abbrev encPhases := encList encCNF
abbrev encGroups := encList (encPair encPhases encPhases)
abbrev encSplit := encPair encPairCNF encGroups

private theorem lefts_poly : ComputableInPolyTime Rectangle.lefts encPairs encPhases :=
  (AutarkyProfile.dedup_poly encCNF).comp (map (fst encCNF encCNF))

private theorem rights_poly : ComputableInPolyTime Rectangle.rights encPairs encPhases :=
  (AutarkyProfile.dedup_poly encCNF).comp (map (snd encCNF encCNF))

theorem neighbours_poly :
    ComputableInPolyTime (fun p : List Pair × CNF Nat => neighbours p.1 p.2)
      (encPair encPairs encCNF) encPhases := by
  let arg := encPair encPairs encCNF
  let ctx := fst arg encCNF
  have test := contains ctx.fst' (ctx.snd'.prod (snd arg encCNF))
  exact filterWithInput (rights_poly.comp (fst encPairs encCNF)) test

theorem states_poly : ComputableInPolyTime states encPairs (encList encPhases) :=
  (AutarkyProfile.dedup_poly encPhases).comp (mapWithInput lefts_poly neighbours_poly)

theorem members_poly :
    ComputableInPolyTime (fun p : List Pair × List (CNF Nat) => members p.1 p.2)
      (encPair encPairs encPhases) encPhases := by
  let arg := encPair encPairs encPhases
  let ctx := fst arg encCNF
  have nearby := neighbours_poly.comp (ctx.fst'.prod (snd arg encCNF))
  have test := nearby.beq ctx.snd'
  exact filterWithInput (lefts_poly.comp (fst encPairs encPhases)) test

theorem compile_poly : ComputableInPolyTime compile encCut encSplit := by
  have header := Rectangle.slice_poly.comp ((fst encFactor encNames).fst'.prod (snd encFactor encNames))
  have groups : ComputableInPolyTime (fun ps : List Pair => (states ps).map fun s => (members ps s,s))
      encPairs encGroups := mapWithInput states_poly (members_poly.prod (snd encPairs encPhases))
  exact header.prod (groups.comp Rectangle.pairs_poly)

theorem eval_poly :
    ComputableInPolyTime (fun p : Split × List Nat => eval p.1 (TernaryTable.assignment p.2))
      (encPair encSplit encNames) encBool := by
  let arg := encPair encSplit encNames
  let encGroup := encPair encPhases encPhases
  let sample := snd encSplit encNames
  let base := (fst encSplit encNames).fst'
  have letEval {F : (Split × List Nat) → CNF Nat} (cf : ComputableInPolyTime F arg encCNF) :=
    CNF.computableInPolyTime_eval (σ := fun p : Split × List Nat => TernaryTable.assignment p.2) cf
      (contains (fst arg encNat).snd' (snd arg encNat))
  let group := snd arg encGroup
  let within := (fst arg encGroup).snd'
  have checkLeft := TernaryTable.phaseSat_poly.comp (group.fst'.prod within)
  have checkRight := TernaryTable.phaseSat_poly.comp (group.snd'.prod within)
  have groupEval : ComputableInPolyTime
      (fun p : (Split × List Nat) × Group => evalGroup p.2 (TernaryTable.assignment p.1.2))
      (encPair arg encGroup) encBool := by
    exact bool_and' checkLeft checkRight
  have check := anyWithInput
    (test := fun (p : Split × List Nat) g => evalGroup g (TernaryTable.assignment p.2))
    (fst encSplit encNames).snd' groupEval
  exact bool_and' (bool_and' (letEval base.fst') (letEval base.snd')) check

end CanonicalResidual.PhaseJoin.Neighbourhood

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.compile_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.eval_poly
