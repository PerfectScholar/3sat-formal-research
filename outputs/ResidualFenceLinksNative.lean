import ResidualFenceLinks
import ResidualGuardDiscoveryNative

/-! A native multitape bound for all offered link certificates, including failures. -/
namespace CanonicalResidual.FenceLinks

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encNames := encList encNat
private abbrev encCenter := encPair encCNF encNat
private abbrev encVertex := encPair encCenter encNat
private abbrev encPairOfVertices := encPair encVertex encNat
private abbrev encPlan := encPair encNames (encPair encNat encBool)
private abbrev encCheck := encPair encCNF encPlan

private theorem linked_poly :
    ComputableInPolyTime (fun p : ((CNF Nat × Nat) × Nat) × Nat =>
      linked p.1.1.1 p.1.1.2 p.1.2 p.2) encPairOfVertices encBool := by
  let data := fst encPairOfVertices encRow
  let row := snd encPairOfVertices encRow
  let hit := UniformAutarky.touchesAt_poly
  exact anyWithInput (test := fun (p : ((CNF Nat × Nat) × Nat) × Nat) r =>
    CommonPivot.touches p.1.1.2 r && CommonPivot.touches p.1.2 r && CommonPivot.touches p.2 r)
    (fst encVertex encNat).fst'.fst'
    (bool_and' (bool_and' (hit.comp (data.fst'.fst'.snd'.prod row))
      (hit.comp (data.fst'.snd'.prod row))) (hit.comp (data.snd'.prod row)))

private theorem adjacentOrSame_poly :
    ComputableInPolyTime (fun p : ((CNF Nat × Nat) × Nat) × Nat =>
      adjacentOrSame p.1.1.1 p.1.1.2 p.1.2 p.2) encPairOfVertices encBool := by
  let ctx := fst encVertex encNat
  let w := snd encVertex encNat
  exact bool_or.comp ((bool_or.comp ((beq w ctx.fst'.snd').prod (beq w ctx.snd'))).prod linked_poly)

private theorem eligible_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × Nat =>
      p.2 == p.1.2 || p.1.1.distinctVars.all (adjacentOrSame p.1.1 p.1.2 p.2))
      encVertex encBool := by
  let ctx := fst encCenter encNat
  let v := snd encCenter encNat
  have names := (CNF.computableInPolyTime_distinctVars encNat).comp ctx.fst'
  have scan := allWithInput (test := fun (p : (CNF Nat × Nat) × Nat) w =>
    adjacentOrSame p.1.1 p.1.2 p.2 w) names adjacentOrSame_poly
  exact bool_or.comp ((beq v ctx.snd').prod scan)

theorem candidate_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => candidate p.1 p.2) encCenter encNames :=
  filterWithInput ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNat)) eligible_poly

private theorem proposedPlans_poly : ComputableInPolyTime proposedPlans encCNF (encList encPlan) := by
  let hub := snd encCNF encNat
  have proposal (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat =>
      (candidate p.1 p.2,p.2,b)) encCenter encPlan :=
    candidate_poly.prod (hub.prod (const b))
  exact flatMapWithInput (f := proposed) (CNF.computableInPolyTime_distinctVars encNat)
    (cons' (proposal false) (cons' (proposal true) (const [])))

private theorem pays_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Plan) × Clause Nat => pays p.1.1 p.1.2 p.2)
      (encPair encCheck encRow) encBool := by
  let ctx := encPair encCheck encRow
  let data := fst ctx encLit
  let lit := snd ctx encLit
  let plan := data.fst'.snd'
  let args := (data.fst'.fst'.prod plan.snd').prod lit.fst'
  have member := UniformAutarky.member_poly.comp (plan.fst'.prod lit.fst')
  have eq := beq (GuardDiscovery.offer_poly.comp args) lit.snd'
  exact anyWithInput (snd encCheck encRow) (bool_and' member eq)

theorem check_poly :
    ComputableInPolyTime (fun p : CNF Nat × Plan => check p.1 p.2) encCheck encBool := by
  let data := fst encCheck encRow
  let row := snd encCheck encRow
  let picks := (fst (encPair encCheck encRow) encLit).fst'.snd'.fst'
  let lit := (snd (encPair encCheck encRow) encLit).fst'
  have touches : ComputableInPolyTime (fun p : (CNF Nat × Plan) × Clause Nat =>
      UniformAutarky.touches p.1.2.1 p.2) (encPair encCheck encRow) encBool :=
    anyWithInput row (UniformAutarky.member_poly.comp (picks.prod lit))
  exact allWithInput (fst encCNF encPlan) (bool_or.comp ((bool_not.comp touches).prod pays_poly))

theorem chosen_poly : ComputableInPolyTime chosen encCNF encNames := by
  have safe : ComputableInPolyTime plans encCNF (encList encPlan) :=
    filterWithInput proposedPlans_poly check_poly
  exact flatMapWithInput (f := fun (_ : CNF Nat) (p : Plan) => p.1) safe (snd encCNF encPlan).fst'

set_option maxHeartbeats 2000000 in
theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have args : ComputableInPolyTime (fun f : CNF Nat => (f,chosen f)) encCNF (encPair encCNF encNames) :=
    id'.prod chosen_poly
  exact UniformAutarky.erase_poly.comp args

end CanonicalResidual.FenceLinks

#print axioms CanonicalResidual.FenceLinks.step_poly
