import ResidualCyclicWindowAffineLocalRebaseSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open TwoTerminal (Names)
open AffineRelativeBasis (select)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3200000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev N := encNat
private abbrev K := encList N
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev Bank := encPair S G
private abbrev P := encPair Bank K
private abbrev O := encOption B

theorem confined_poly : ComputableInPolyTime (fun p : Names × Eqn => confined p.1 p.2) (encPair K E) B := by
  let inp := encPair K E
  let vs := encAffineEquation_vars_polyTime N (snd K E)
  let has := contains (fst inp N).fst' (snd inp N)
  let inside := allWithInput (test := fun (p : Names × Eqn) v => p.1.contains v) vs has
  let outside := allWithInput (test := fun (p : Names × Eqn) v => !p.1.contains v) vs (bool_not.comp has)
  exact bool_or' inside outside

private theorem encodes_poly : ComputableInPolyTime encodes E F :=
  Cofactor.AffineHorn.linkRows_poly.comp ((encAffineEquation_vars_polyTime N id').prod
    (encAffineEquation_rhs_polyTime N id'))

attribute [local irreducible] encodes BinaryCheck.check in
theorem checks_poly : ComputableInPolyTime (fun p : CNF Nat × Eqn => checks p.1 p.2) (encPair F E) B := by
  let eqn := snd F E
  let width := (length_list N).comp (encAffineEquation_vars_polyTime N eqn)
  let narrow := unary_le' width (const (encOut := U) 2)
  let yes := BinaryCheck.check_poly.comp ((encodes_poly.comp eqn).prod (fst F E))
  exact (bool_and' narrow yes).of_enc_eq fun p => by simp [checks,checksClauses_eq]


attribute [local irreducible] checks AffineWidthTwo.candidates in
theorem prepare_poly : ComputableInPolyTime prepare S Bank := by
  let clause := (fst S E).snd'
  let test := checks_poly.comp (clause.prod (snd S E))
  let collect := filterWithInput (test := fun (s : State) e => checks s.2 e)
    (AffineWidthTwo.candidates_poly.comp (fst G F)) test
  exact id'.prod collect

attribute [local irreducible] confined select in
theorem strengthen_poly :
    ComputableInPolyTime (fun p : Catalog × Names => strengthen p.1 p.2) P S := by
  let bank := fst Bank K
  let e := snd P E
  let loc := confined_poly.comp ((fst P E).snd'.prod e)
  let kept := filterWithInput (test := fun (p : Catalog × Names) e => confined p.2 e) bank.snd' loc
  let active := bank.fst'.fst'
  let ambient := CutStream.cutBoard_poly.comp (active.prod (snd Bank K))
  let add := AffineRelativeBasis.select_poly.comp (ambient.prod kept)
  exact (listAppend' active add).prod bank.fst'.snd'

attribute [local irreducible] strengthen PartialJoin.offer XORSAT.solve in
theorem offer_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : Catalog × Names => offer rankCap localCap p.1 p.2) P O := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst S K).fst'
  let next := PartialJoin.offer_poly rankCap localCap
  exact (live.ite next (const (encOut := O) (some false))).comp (strengthen_poly.prod (snd Bank K))

attribute [local irreducible] offer Marginal.layout in
theorem pick_poly (rankCap localCap : Nat) : ComputableInPolyTime (pick rankCap localCap) S O :=
  (findSome_poly (Marginal.layout_poly.comp (fst S G)) (offer_poly rankCap localCap)).comp prepare_poly

attribute [local irreducible] pick PartialJoin.solveResidual in
theorem solveResidual_poly (rankCap localCap : Nat) : ComputableInPolyTime (solveResidual rankCap localCap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (pick_poly rankCap localCap) (PartialJoin.solveResidual_poly rankCap localCap)

attribute [local irreducible] pick Orientation.reduced in
private theorem branch_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch rankCap localCap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (pick_poly rankCap localCap).comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly (rankCap localCap : Nat) : ComputableInPolyTime (attempt rankCap localCap) S O := by
  have merge : ComputableInPolyTime Orientation.merge (encPair O O) O := ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)
  let orient (t : Bool) := (branch_poly rankCap localCap).comp
    (((fst U G).prod (const (encOut := B) t)).prod (snd U G))
  exact Orientation.recognized_poly.ite ((merge.comp ((orient false).prod (orient true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt PartialJoin.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryCNF rankCap localCap) F O :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rankCap localCap).comp TwoEdgePaths.image_poly)
    (PartialJoin.tryCNF_poly rankCap localCap)

#print axioms tryCNF_poly

#print axioms confined_poly
#print axioms checks_poly
#print axioms prepare_poly
#print axioms strengthen_poly
#print axioms offer_poly
#print axioms pick_poly
#print axioms solveResidual_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase
