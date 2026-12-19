import ModThreeMixedExclusiveRows
import ModThreeMixedExclusiveChoiceNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveRows

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Signatures (Trace encTrace prepare_poly)
open PinSummary.ExteriorScope
open ExclusiveChoice (Scope Demands ports)

set_option maxHeartbeats 3350000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encElem
private abbrev R := encRow
private abbrev S := encSystem
private abbrev L := BatchBinary.encLit
private abbrev Cl := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev D := encList V
private abbrev A := GuardImplicationTable.encOracle
private abbrev T := encPair E U
private abbrev O := encOption B
private abbrev TraceCode := encPair U (encPair encTrace C)

theorem permits_poly : ComputableInPolyTime (fun p : Row × F => permits p.1 p.2) (encPair R E) B := by
  have test : ComputableInPolyTime (fun p : F × F => p.1 - p.2 != 2) (encPair E E) B := .of_finite _
  exact test.comp ((snd R E).prod (rowRhs_poly.comp (fst R E)))

theorem compileRow_poly : ComputableInPolyTime compileRow R C := by
  let test := permits_poly.comp ((fst R T).prod (snd R T).fst')
  let terms := CoordinateMasks.activeSupport_poly
  let no := filterWithInput (test := fun (r : Row) (p : F × Nat) => !permits r p.1)
    terms (bool_not.comp test)
  let yes := filterWithInput (test := fun (r : Row) (p : F × Nat) => permits r p.1) terms test
  let index := unary_to_binary.comp (snd E U)
  have single : ComputableInPolyTime unit T Cl :=
    cons' (index.prod (const (encOut := B) false)) (const [])
  have pos : ComputableInPolyTime (fun p : F × Nat => (p.2,true)) T L :=
    index.prod (const (encOut := B) true)
  let zeroOK := permits_poly.comp ((id' (encIn := R)).prod (const (encOut := E) 0))
  exact zeroOK.ite ((map single).comp no) (cons' ((map pos).comp yes) (const []))

theorem compiled_poly : ComputableInPolyTime compiled S C :=
  flatMapWithInput (f := fun (_ : System) r => compileRow r) id' (compileRow_poly.comp (snd S R))

theorem short_poly : ComputableInPolyTime short Cl B :=
  unary_le' (length_list L) (const 2)

theorem binary_poly : ComputableInPolyTime binary C C := filter short_poly

theorem demands_poly : ComputableInPolyTime demands C D := by
  let labels := map (fst N B)
  let long := filter (bool_not.comp short_poly)
  exact (map labels).comp long

private theorem choice_poly : ComputableInPolyTime (fun p : Oracle × Demands =>
    (ExclusiveChoice.compress p.1 p.2).map (ExclusiveChoice.accept p.1)) (encPair A D) O := by
  let q := encPair A D
  exact optionMapWithInput (f := fun (p : Oracle × Demands) v => ExclusiveChoice.accept p.1 v)
    ExclusiveChoice.compress_poly (ExclusiveChoice.accept_poly.comp ((fst q V).fst'.prod (snd q V)))

attribute [local irreducible] ExclusiveChoice.compress ExclusiveChoice.accept GuardImplicationTable.build in
theorem settle_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => settle p.1 p.2) (encPair C D) O := by
  let g := fst C D
  let ds := snd C D
  let basic := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp g)
  let o := GuardImplicationTable.build_poly.comp g
  exact ((listIsEmpty' V).comp ds).ite basic (choice_poly.comp (o.prod ds))

attribute [local irreducible] GuardImplicationTable.build ExclusiveChoice.check ports compiled in
theorem finishWith_poly {ending : CNF Nat → Demands → Option Bool}
    (cost : ComputableInPolyTime (fun p : CNF Nat × Demands => ending p.1 p.2) (encPair C D) O) :
    ComputableInPolyTime (fun p : CNF Nat × System => finishWith ending p.1 p.2) (encPair C S) O := by
  let q := encPair A S
  let support := ExclusiveChoice.ports_poly.comp (snd q R)
  let lookup := ExclusiveChoice.check_poly.comp ((fst q R).fst'.prod support)
  let checks := allWithInput (test := fun (p : Oracle × System) r =>
    ExclusiveChoice.check p.1 (ports r)) (snd A S) lookup
  let oracle := GuardImplicationTable.build_poly.comp (fst C S)
  let checked := checks.comp (oracle.prod (snd C S))
  let g := listAppend' (fst C C) (binary_poly.comp (snd C C))
  let view := g.prod (demands_poly.comp (snd C C))
  let h := compiled_poly.comp (snd C S)
  exact checked.ite (cost.comp (view.comp ((fst C S).prod h))) (const none)

theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × System => finish p.1 p.2) (encPair C S) O :=
  finishWith_poly (ending := settle) settle_poly

theorem residual_poly : ComputableInPolyTime residual S S := by
  have available : ComputableInPolyTime PairMasks.available R B :=
    unary_le' ((length_list T).comp CoordinateMasks.activeSupport_poly) (const 2)
  exact filter (bool_not.comp available)

theorem runWith_poly {ending : CNF Nat → Demands → Option Bool}
    (cost : ComputableInPolyTime (fun p : CNF Nat × Demands => ending p.1 p.2) (encPair C D) O) :
    ComputableInPolyTime (runWith ending) S O :=
  (finishWith_poly cost).comp (PairMasks.Contract.core_poly.prod residual_poly)

theorem run_poly : ComputableInPolyTime run S O :=
  runWith_poly (ending := settle) settle_poly

attribute [local irreducible] MixedMasks.forms run ExclusiveChoice.verdict in
theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceCode O := by
  let attempt := run_poly.comp MixedMasks.forms_poly
  have poly := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    attempt ExclusiveChoice.verdict_poly ((optionSome B).comp (snd TraceCode B))
  apply poly.of_enc_eq
  intro p
  unfold verdict
  simp only [Function.comp_apply]
  cases run (MixedMasks.forms p.1 p.2.1 p.2.2) <;> rfl

theorem solveWith_poly {ending : Nat → Trace → CNF Nat → Option Bool}
    (cost : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => ending p.1 p.2.1 p.2.2) TraceCode O) :
    ComputableInPolyTime (solveWith ending) encProblem O := by
  let sys := fst encInput C
  let side := snd encInput C
  let prepared := prepare_poly.comp sys
  let test := bool_and' (Split.input_checks_poly.comp sys)
    (checkSide_poly.comp ((encInput_width_polyTime sys).prod side))
  let ctx := fst encProblem encTrace
  let n := encInput_width_polyTime (sys.comp ctx)
  let traceIn := n.prod ((snd encProblem encTrace).prod (side.comp ctx))
  have follow : ComputableInPolyTime (fun p : Problem × Trace => ending p.1.1.width p.2 p.1.2)
      (encPair encProblem encTrace) O := cost.comp traceIn
  exact test.ite (optionElimWithInput (body := fun (q : Problem) ps => ending q.1.width ps q.2)
    prepared (const (some false)) follow) (const none)

theorem solve_poly : ComputableInPolyTime solve encProblem O :=
  solveWith_poly (ending := verdict) verdict_poly

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveRows

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveExclusiveRows (q : Dominance.Input) : Option Bool :=
  ModThreeDense.MixedMasks.Relative.ExclusiveRows.solve (problem q)

theorem solveExclusiveRows_exact {q : Dominance.Input} {b : Bool} (hit : solveExclusiveRows q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Relative.ExclusiveRows.solve_exact hit).trans (problem_exact q)

theorem solveExclusiveRows_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveExclusiveRows (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveExclusiveRows_exact hit).trans (Dominance.compile_exact cs)

theorem solveExclusiveRows_poly : ComputableInPolyTime solveExclusiveRows Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Relative.ExclusiveRows.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
