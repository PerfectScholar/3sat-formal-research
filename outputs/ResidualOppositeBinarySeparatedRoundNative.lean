import ResidualOppositeBinarySeparatedRound

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open Feedback (Target Pending offer offer_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev Q := encQuery
private abbrev E := encPair N N
private abbrev T := encPair E B
private abbrev K := encList T
private abbrev P := encPair K K
private abbrev R := encPair K P

theorem exteriorOpen_poly : ComputableInPolyTime exteriorOpen Q B := by
  have inspect := XORSAT.computableInPolyTime_solve.comp
    ((fst G encCNF).comp (settle_poly.comp augment_poly))
  exact bool_and' inspect (bool_not.comp mixedScan_poly)

theorem outerRetain_poly :
    ComputableInPolyTime (fun p : Query × Pending => outerRetain p.1 p.2) (encPair Q K) K := by
  let env := encPair Q K
  have test := bool_not.comp (offer_poly.comp ((fst env T).fst'.prod (snd env T)))
  exact filterWithInput (test := fun (p : Query × Pending) t => !offer (p.1,t)) (snd Q K) test

theorem rebuildRound_poly :
    ComputableInPolyTime (fun p : Pending × Pending => rebuildRound p.1 p.2) P K := by
  let t := snd P T
  let coords := t.fst'
  let leftOutside := binary_le' (const 5) coords.fst'
  let rightOutside := binary_le' (const 5) coords.snd'
  have test := leftOutside.ite (contains (fst P T).fst' t) (rightOutside.ite (const true) t.snd')
  have branch : ComputableInPolyTime
      (fun p : (Pending × Pending) × Target =>
        if 5 ≤ p.2.1.1 then p.1.1.contains p.2 else if 5 ≤ p.2.1.2 then true else p.2.2)
      (encPair P T) B :=
    test.of_enc_eq (fun _ => by simp only [decide_eq_true_eq])
  exact filterWithInput (test := fun (p : Pending × Pending) t =>
    if 5 ≤ t.1.1 then p.1.contains t else if 5 ≤ t.1.2 then true else t.2) (snd K K) branch

theorem sharedRound_poly : ComputableInPolyTime sharedRound (encPair Q R) (encOption P) := by
  let rest := snd Q R
  let prepare := (outerRetain_poly.comp ((fst Q R).prod rest.fst')).prod rest.snd'
  let left := rebuildRound_poly.comp ((fst K P).prod (snd K P).fst')
  let right := rebuildRound_poly.comp ((fst K P).prod (snd K P).snd')
  let accept := (optionSome P).comp ((left.prod right).comp prepare)
  exact (exteriorOpen_poly.comp (fst Q R)).ite accept (const none)

theorem empty_clause_stops_without_exterior_names :
    mixedScan (exteriorOnly [[]]) = false ∧ exteriorOpen (exteriorOnly [[]]) = false := by
  decide +kernel

theorem one_round_keeps_only_opposite_shell_signs :
    sharedRound (exteriorOnly [],([],([((3,4),false),((3,4),true)],
      [((1,2),false),((1,2),true)]))) = some ([((3,4),true)],[((1,2),true)]) := by
  decide +kernel

end CanonicalResidual.OppositeBinaryBalance.Separated
