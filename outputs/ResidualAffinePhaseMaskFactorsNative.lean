import ResidualAffinePhaseMaskFactors
import ResidualScopeGuardFactorNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineClauseLearning (pin_poly)
open TwoTerminal (Names)

private abbrev N := encNat
private abbrev K := encList N
private abbrev Z := encList K
private abbrev B := encBool
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev Q := encQuery
private abbrev O := encOption B
private abbrev D := encPair K E
private abbrev J := encList D
private abbrev I := encPair D encUnary
private abbrev A := encList B
private abbrev T := encPair G Z
private abbrev P := encPair Q K

set_option maxHeartbeats 800000

attribute [local irreducible] Orbit.kernel AffineSharedElimination.run AffineRows.project

theorem restricted_poly : ComputableInPolyTime (fun p : Names × Eqn => restricted p.1 p.2) (encPair K E) E := by
  let input := encPair K E
  have vars : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop
  have kept := filterWithInput (encIn := input) (encA := N)
    (test := fun p v => p.1.contains v) (vars.comp (snd K E)) (contains (fst input N).fst' (snd input N))
  exact encAffineEquation_mk_polyTime N kept (const false)

theorem jobs_poly : ComputableInPolyTime (fun p : Equations × Blocks => jobs p.1 p.2) T J := by
  let ZK := encPair T K
  let k := (fst ZK E).snd'
  let e := snd ZK E
  have written := k.prod (restricted_poly.comp (k.prod e))
  have each := mapWithInput (encIn := ZK) (encA := E)
    (f := fun p e => (p.2,restricted p.2 e)) (fst T K).fst' written
  exact flatMapWithInput (encIn := T) (encA := K) (encB := D)
    (f := fun p b => p.1.map (fun e => (b,restricted b e))) (snd G Z) each

theorem failed_poly : ComputableInPolyTime (fun p : Jobs × List Bool => failed p.1 p.2) (encPair J A) Z := by
  let input := encPair J A
  let p := fst input I
  let i := snd input I
  have reply := listGetDWithInput p.snd' i.snd' false
  have reject : ComputableInPolyTime
      (fun p : (Jobs × List Bool) × ((Names × Eqn) × Nat) => !(p.1.2[p.2.2]?.getD false)) (encPair input I) B := by
    simpa only [List.getD_eq_getElem?_getD,Function.comp_def] using bool_not.comp reply
  have indices := (zipIdx D).comp (fst J A)
  have missing := filterWithInput (encIn := input) (encA := I)
    (test := fun p i => !(p.2[i.2]?.getD false)) indices reject
  exact (map (fst D encUnary).fst').comp missing

attribute [local irreducible] jobs failed in
theorem passes_poly : ComputableInPolyTime (fun p : Equations × Blocks => passes p.1 p.2) T Z := by
  let input := encPair J T
  let req := fst J T
  let source := snd J T
  have kernel := Orbit.kernel_poly.comp source.fst'
  have eqs := (map (snd K E)).comp req
  have answer : ComputableInPolyTime (fun p : Jobs × (Equations × Blocks) =>
      (AffineSharedElimination.run (Orbit.kernel p.2.1,p.1.map Prod.snd)).2) input A :=
    (AffineSharedElimination.run_poly.comp (kernel.prod eqs)).snd'
  have no : ComputableInPolyTime (fun p : Jobs × (Equations × Blocks) =>
      failed p.1 ((AffineSharedElimination.run (Orbit.kernel p.2.1,p.1.map Prod.snd)).2)) input Z :=
    failed_poly.comp (req.prod answer)
  let choices := encPair Z Z
  have test := bool_not.comp (contains (fst choices K).snd' (snd choices K))
  have keep := filterWithInput (encIn := choices) (encA := K)
    (test := fun p b => !p.2.contains b) (fst Z Z) test
  have prep : ComputableInPolyTime (fun p : Equations × Blocks => (jobs p.1 p.2,p)) T input :=
    jobs_poly.prod (id' (encIn := T))
  unfold passes
  exact (keep.comp (source.snd'.prod no)).comp prep

theorem outsideNames_poly : ComputableInPolyTime (fun p : Equations × Names => outsideNames p.1 p.2)
    (encPair G K) K := by
  let input := encPair G K
  let p := fst input N
  let n := snd input N
  exact filterWithInput (encIn := input) (encA := N) (test := fun p v => !p.2.contains v)
    (AffineRows.labels_poly.comp (fst G K)) (bool_not.comp (contains p.snd' n))

theorem projectAway_poly : ComputableInPolyTime (fun p : Query × Names => projectAway p.1 p.2) P Q := by
  let q := fst Q K
  let hidden := snd Q K
  exact (AffineRows.project_poly.comp (q.fst'.prod hidden)).prod q.snd'

attribute [local irreducible] outsideNames projectAway in
theorem observed_poly : ComputableInPolyTime observed Q Q := by
  have names := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  have hidden := outsideNames_poly.comp ((fst G C).prod names)
  have prep : ComputableInPolyTime (fun q : Query => (q,outsideNames q.1 q.2.distinctVars)) Q P :=
    (id' (encIn := Q)).prod hidden
  unfold observed
  exact projectAway_poly.comp prep

attribute [local irreducible] outsideNames projectAway TwoTerminal.localRows in
theorem piece_poly : ComputableInPolyTime (fun p : Query × Names => piece p.1 p.2) P Q := by
  let q := fst Q K
  let b := snd Q K
  have hidden := outsideNames_poly.comp (q.fst'.prod b)
  have body := TwoTerminal.localRows_poly.comp (q.snd'.prod b)
  have prep : ComputableInPolyTime (fun p : Query × Names =>
      ((p.1.1,TwoTerminal.localRows p.1.2 p.2),outsideNames p.1.1 p.2)) P P :=
    (q.fst'.prod body).prod hidden
  unfold piece
  exact projectAway_poly.comp prep

attribute [local irreducible] projectAway TwoTerminal.outsideRows in
theorem rest_poly : ComputableInPolyTime (fun p : Query × Blocks => rest p.1 p.2) (encPair Q Z) Q := by
  let q := fst Q Z
  let joined := (flatten N).comp (snd Q Z)
  have body := TwoTerminal.outsideRows_poly.comp (q.snd'.prod joined)
  have prep : ComputableInPolyTime (fun p : Query × Blocks =>
      ((p.1.1,TwoTerminal.outsideRows p.1.2 p.2.flatten),p.2.flatten)) (encPair Q Z) P :=
    (q.fst'.prod body).prod joined
  unfold rest
  exact projectAway_poly.comp prep

attribute [local irreducible] piece rest observed passes ClosedComponentSqueeze.components in
theorem packets_poly : ComputableInPolyTime packets Q (encList Q) := by
  let q := fst Q Z
  let input := encPair Q Z
  have each := piece_poly.comp ((fst input K).fst'.prod (snd input K))
  have all := mapWithInput (encIn := input) (encA := K) (f := fun p b => piece p.1 b) (snd Q Z) each
  have bs := ClosedComponentSqueeze.components_poly.comp (snd G C)
  have checked := passes_poly.comp ((fst G C).prod bs)
  have prep : ComputableInPolyTime (fun q : Query =>
      (q,passes q.1 (ClosedComponentSqueeze.components q.2))) Q input := (id' (encIn := Q)).prod checked
  have stage : ComputableInPolyTime (fun p : Query × Blocks => rest p.1 p.2 :: p.2.map (piece p.1))
      input (encList Q) := cons' rest_poly all
  unfold packets
  exact stage.comp (prep.comp observed_poly)

theorem packetSolve_poly : ComputableInPolyTime packetSolve Q O :=
  CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect_poly.comp
    ((map AffineClauseVolume.BoundedOverlap.solve_poly).comp packets_poly)

theorem solve_poly : ComputableInPolyTime solve Q O := by
  have returnBit := (optionSome B).comp (snd Q B)
  exact (optionElimWithInput (body := fun (_ : Query) bit => some bit) packetSolve_poly
    AffineClauseVolume.BoundedOverlap.solve_poly returnBit).of_enc_eq
    (fun q => by unfold solve; cases packetSolve q <;> rfl)

theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have found := beq tryMask_poly (const (some true))
  have unit := pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact found.ite ((cons' unit q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
