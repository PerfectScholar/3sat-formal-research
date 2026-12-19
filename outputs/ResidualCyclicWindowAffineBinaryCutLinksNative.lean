import ResidualCyclicWindowAffineBinaryCutLinksSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open TwoTerminal (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3400000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev C := encPair S K
private abbrev P := encPair K G
private abbrev Out := encOption B
private abbrev GuardOracle := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.encOracle
private abbrev Data := encPair S (encPair GuardOracle G)

private theorem forbidden_poly :
    ComputableInPolyTime (fun p : (Names × Eqn) × Bool => forbidden p.1.1 p.1.2 p.2)
      (encPair (encPair K E) B) G := by
  let ctx := fst (encPair K E) B
  let bit := snd (encPair K E) B
  let side := TwoBitContraction.rim_poly.comp ctx
  let sign := encAffineEquation_rhs_polyTime N ctx.snd'
  let reflected := bool_not.comp (bool_xor.comp (sign.prod bit))
  let right := encAffineEquation_mk_polyTime N side reflected
  exact cons' OneBitBranch.pin_poly (cons' right (const (encOut := G) []))

attribute [local irreducible] forbidden in
theorem exclusions_poly :
    ComputableInPolyTime (fun p : Names × Rows => exclusions p.1 p.2) P (encList G) := by
  let ctx := fst P E
  let pair := ctx.fst'.prod (snd P E)
  let build (b : Bool) := forbidden_poly.comp (pair.prod (const (encOut := B) b))
  let two := cons' (build false) (cons' (build true) (const (encOut := encList G) []))
  exact flatMapWithInput (f := fun (p : Names × Rows) e => [forbidden p.1 e false,forbidden p.1 e true])
    (snd K G) two

attribute [local irreducible] CutStream.cutBoard CutStream.cutRows Readings.assemble exclusions in
theorem lifted_poly : ComputableInPolyTime (fun p : State × Names => lifted p.1 p.2) C S := by
  let g := snd S K
  let input := (fst S K).fst'.prod g
  let denied := exclusions_poly.comp (g.prod (PartialJoin.cutRows_poly.comp input))
  exact Readings.assemble_poly.comp ((CutStream.cutBoard_poly.comp input).prod denied)

private theorem relabel_poly :
    ComputableInPolyTime (CNF.relabel Readings.old) F F := by
  let even := binary_mul' (const (encOut := N) 2) (fst N B)
  let lit := even.prod (snd N B)
  exact ((map (map lit)).of_enc_eq fun _ => rfl)

attribute [local irreducible] lifted in
theorem compile_poly : ComputableInPolyTime (fun p : State × Names => compile p.1 p.2) C S :=
  lifted_poly.fst'.prod (listAppend' (relabel_poly.comp (fst S K).snd') lifted_poly.snd')

attribute [local irreducible] compile Regional.attempt in
theorem offer_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : State × Names => offer rankCap localCap p.1 p.2) C Out :=
  (Regional.attempt_poly rankCap localCap).comp compile_poly

attribute [local irreducible] offer ProjectedCut.catalog LocalRebase.strengthen in
theorem atCut_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : ProjectedCut.Cache × Names => atCut rankCap localCap p.1 p.2) (encPair Data K) Out := by
  let g := snd Data K
  let repl := LocalRebase.strengthen_poly.comp (ProjectedCut.catalog_poly.prod g)
  exact (offer_poly rankCap localCap).comp (repl.prod g)

attribute [local irreducible] Marginal.layout atCut in
theorem pick_poly (rankCap localCap : Nat) : ComputableInPolyTime (pick rankCap localCap) S Out := by
  let parts := Marginal.layout_poly.comp (fst S (encPair GuardOracle G))
  exact ((findSome_poly parts (atCut_poly rankCap localCap)).comp ProjectedCut.prepare_poly).of_enc_eq fun s => rfl

attribute [local irreducible] pick ProjectedCut.solveResidual in
theorem solveResidual_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (solveResidual rankCap localCap) S Out :=
  BinaryTorsoPath.Mixed.orElse_poly (pick_poly rankCap localCap) (ProjectedCut.solveResidual_poly rankCap localCap)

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

attribute [local irreducible] attempt ProjectedCut.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryCNF rankCap localCap) F Out :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rankCap localCap).comp TwoEdgePaths.image_poly)
    (ProjectedCut.tryCNF_poly rankCap localCap)

#print axioms tryCNF_poly

#print axioms exclusions_poly
#print axioms lifted_poly
#print axioms compile_poly
#print axioms offer_poly
#print axioms atCut_poly
#print axioms pick_poly
#print axioms solveResidual_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks
