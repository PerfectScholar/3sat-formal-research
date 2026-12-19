import ResidualCyclicWindowAffineProjectedCutSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3700000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev O := GuardImplicationTable.encOracle
private abbrev Q := encPair S O
private abbrev D := encPair S (encPair O G)
private abbrev A := encPair D K
private abbrev J := encPair (encPair S O) K
private abbrev P := encPair (encPair F O) K
private abbrev Out := encOption B

private theorem visible_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Oracle) × Names => BoundaryCNF.visiblePorts p.1.1 p.2) P K := by
  let env := fst P N
  let seen := (CNF.computableInPolyTime_vars N).comp env.fst'.fst'
  exact filterWithInput (test := fun (p : (CNF Nat × Oracle) × Names) v => p.1.1.vars.contains v)
    (snd (encPair F O) K) (contains seen (snd P N))

attribute [local irreducible] BoundaryCNF.visiblePorts clauseCheck in
theorem project_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Oracle) × Names => project p.1.1 p.1.2 p.2) P F := by
  let ctx := fst P R
  let candidates := GuardPrivate.catalog_poly.comp visible_poly
  let probe := clauseCheck_poly.comp (ctx.fst'.snd'.prod (snd P R))
  exact filterWithInput (test := fun (p : (CNF Nat × Oracle) × Names) r => clauseCheck p.1.2 r)
    candidates probe

private theorem leftNames_poly :
    ComputableInPolyTime (fun p : Rows × Names => leftNames p.1 p.2) (encPair G K) K := by
  let inp := encPair G K
  let seen := AffineRows.labels_poly.comp (fst G K)
  let belongs := contains (fst inp N).snd' (snd inp N)
  exact filterWithInput (test := fun (p : Rows × Names) v => p.2.contains v) seen belongs

private theorem rightNames_poly :
    ComputableInPolyTime (fun p : Rows × Names => rightNames p.1 p.2) (encPair G K) K := by
  let inp := encPair G K
  let seen := AffineRows.labels_poly.comp (fst G K)
  let belongs := contains (fst inp N).snd' (snd inp N)
  exact filterWithInput (test := fun (p : Rows × Names) v => !p.2.contains v) seen (bool_not.comp belongs)

attribute [local irreducible] project leftNames rightNames in
theorem trim_poly :
    ComputableInPolyTime (fun p : (State × Oracle) × Names => trim p.1.1 p.1.2 p.2) J S := by
  let src := (fst Q K).fst'
  let args := src.fst'.prod (snd Q K)
  let same := src.snd'.prod (fst Q K).snd'
  let left := project_poly.comp (same.prod (leftNames_poly.comp args))
  let right := project_poly.comp (same.prod (rightNames_poly.comp args))
  exact src.fst'.prod (listAppend' left right)

private theorem encodes_poly : ComputableInPolyTime LocalRebase.encodes E F :=
  Cofactor.AffineHorn.linkRows_poly.comp ((encAffineEquation_vars_polyTime N id').prod
    (encAffineEquation_rhs_polyTime N id'))

attribute [local irreducible] LocalRebase.encodes clauseCheck in
theorem check_poly :
    ComputableInPolyTime (fun p : Oracle × Eqn => check p.1 p.2) (encPair O E) B := by
  let src := encPair O E
  let size := (length_list N).comp (encAffineEquation_vars_polyTime N (snd O E))
  let fits := unary_le' size (const (encOut := U) 2)
  let rows := encodes_poly.comp (snd O E)
  let test := clauseCheck_poly.comp ((fst src R).fst'.prod (snd src R))
  let valid := allWithInput (test := fun (p : Oracle × Eqn) r => clauseCheck p.1 r) rows test
  exact (bool_and' fits valid).of_enc_eq (fun _ => by simp [check])

attribute [local irreducible] check GuardImplicationTable.build AffineWidthTwo.candidates in
theorem prepare_poly : ComputableInPolyTime prepare S D := by
  let o := GuardImplicationTable.build_poly.comp (snd G F)
  let filter := AffineWidthTwo.candidates_poly.comp (fst S O).fst'
  let test := check_poly.comp ((fst Q E).snd'.prod (snd Q E))
  let facts := filterWithInput (test := fun (p : State × Oracle) e => check p.2 e) filter test
  let assembled := (fst S O).prod ((snd S O).prod facts)
  exact assembled.comp (id'.prod o)

attribute [local irreducible] trim in
theorem catalog_poly : ComputableInPolyTime (fun p : Cache × Names => catalog p.1 p.2) A (encPair S G) := by
  let c := fst D K
  let x := (c.fst'.prod c.snd'.fst').prod (snd D K)
  exact (trim_poly.comp x).prod c.snd'.snd'

attribute [local irreducible] catalog LocalRebase.offer in
theorem offer_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : Cache × Names => offer rankCap localCap p.1 p.2) A Out :=
  (LocalRebase.offer_poly rankCap localCap).comp (catalog_poly.prod (snd D K))

attribute [local irreducible] Marginal.layout offer in
theorem pick_poly (rankCap localCap : Nat) : ComputableInPolyTime (pick rankCap localCap) S Out :=
  (findSome_poly (Marginal.layout_poly.comp (fst S (encPair O G))) (offer_poly rankCap localCap)).comp prepare_poly

attribute [local irreducible] pick LocalRebase.solveResidual in
theorem solveResidual_poly (rankCap localCap : Nat) : ComputableInPolyTime (solveResidual rankCap localCap) S Out :=
  BinaryTorsoPath.Mixed.orElse_poly (pick_poly rankCap localCap) (LocalRebase.solveResidual_poly rankCap localCap)

attribute [local irreducible] pick Orientation.reduced in
private theorem branch_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch rankCap localCap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) Out :=
  (pick_poly rankCap localCap).comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly (rankCap localCap : Nat) : ComputableInPolyTime (attempt rankCap localCap) S Out := by
  have merge : ComputableInPolyTime Orientation.merge (encPair Out Out) Out := ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)
  let orient (t : Bool) := (branch_poly rankCap localCap).comp
    (((fst U G).prod (const (encOut := B) t)).prod (snd U G))
  exact Orientation.recognized_poly.ite ((merge.comp ((orient false).prod (orient true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt LocalRebase.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryCNF rankCap localCap) F Out :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rankCap localCap).comp TwoEdgePaths.image_poly)
    (LocalRebase.tryCNF_poly rankCap localCap)

#print axioms tryCNF_poly

#print axioms project_poly
#print axioms trim_poly
#print axioms check_poly
#print axioms prepare_poly
#print axioms catalog_poly
#print axioms offer_poly
#print axioms pick_poly
#print axioms solveResidual_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut
