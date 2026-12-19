import ModThreeMixedDemandSupport
import ModThreeMixedExclusiveRowsNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open ExclusiveChoice (Scope Demands)
open Signatures (Trace encTrace)
open BinaryFrameMonomials.SharedProjection (clauseCheck_poly)

set_option maxHeartbeats 3050000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev O := encOption B
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev D := encList V
private abbrev A := GuardImplicationTable.encOracle
private abbrev Frame := encPair A D
private abbrev TraceCode := encPair U (encPair encTrace C)

theorem compatible_poly : ComputableInPolyTime (fun p : Oracle × Nat × Nat => compatible p.1 p.2.1 p.2.2)
    (encPair A (encPair N N)) B := by
  let both := snd A (encPair N N)
  let left := both.fst'.prod (const (encOut := B) false)
  let right := both.snd'.prod (const (encOut := B) false)
  let clause : ComputableInPolyTime (fun p : Oracle × Nat × Nat => [(p.2.1,false),(p.2.2,false)])
      (encPair A (encPair N N)) R := cons' left (cons' right (const []))
  exact bool_not.comp (clauseCheck_poly.comp ((fst A (encPair N N)).prod clause))

attribute [local irreducible] compatible in
theorem supported_poly : ComputableInPolyTime (fun p : (Oracle × Demands) × Nat => supported p.1.1 p.1.2 p.2)
    (encPair Frame N) B := by
  let q := encPair Frame N
  let scope := snd q V
  let ctx := fst (encPair q V) N
  let i := ctx.fst'.snd'
  let j := snd (encPair q V) N
  let test := compatible_poly.comp (ctx.fst'.fst'.fst'.prod (i.prod j))
  let one := anyWithInput (test := fun (p : ((Oracle × Demands) × Nat) × Scope) j =>
    compatible p.1.1.1 p.1.2 j) scope test
  exact allWithInput (test := fun (p : (Oracle × Demands) × Nat) xs => xs.any (compatible p.1.1 p.2))
    (fst Frame N).snd' one

attribute [local irreducible] supported in
theorem step_poly : ComputableInPolyTime (fun p : Oracle × Demands => step p.1 p.2) Frame D := by
  let q := encPair Frame V
  let test := supported_poly.comp ((fst q N).fst'.prod (snd q N))
  let keep := filterWithInput (test := fun (p : (Oracle × Demands) × Scope) i =>
    supported p.1.1 p.1.2 i) (snd Frame V) test
  exact mapWithInput (f := fun (p : Oracle × Demands) xs => xs.filter (supported p.1 p.2)) (snd A D) keep

theorem step_bits (o : Oracle) (ds : Demands) : (D (step o ds)).length ≤ (D ds).length := by
  apply length_encList_map_le
  intro xs _
  exact length_encList_sublist N (show (xs.filter (supported o ds)).Sublist xs from List.filter_sublist)

private theorem mass_poly : ComputableInPolyTime mass D U :=
  (length_list N).comp (ComputableInPolyTime.flatten N)

attribute [local irreducible] step in
theorem close_poly : ComputableInPolyTime (fun p : Oracle × Demands => close p.1 p.2) Frame D := by
  let src := snd A D
  exact (iterateWith_spec (par := Prod.fst) (step := step) (fst A D) (mass_poly.comp src) src step_poly
    (fun p _ ds => (D ds).length ≤ (D p.2).length)
    (fun _ => le_rfl) (fun p _ ds _ h => (step_bits p.1 ds).trans h)
    (size := fun p => (D p.2).length) src.polyBounded_length (fun _ _ _ _ h => h)).1

private theorem shortScope_poly : ComputableInPolyTime shortScope V B :=
  unary_le' (length_list N) (const 2)

private theorem positive_poly : ComputableInPolyTime ExclusiveRows.positive V R :=
  map ((id' (encIn := N)).prod (const (encOut := B) true))

attribute [local irreducible] ExclusiveRows.positive ExclusiveRows.settle in
theorem terminal_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => terminal p.1 p.2) (encPair C D) O := by
  let ds := snd C D
  let ok := allWithInput (test := fun (_ : CNF Nat × Demands) xs => shortScope xs)
    ds (shortScope_poly.comp (snd (encPair C D) V))
  let combined := listAppend' (fst C D) ((map positive_poly).comp ds)
  let direct := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp combined)
  exact ok.ite direct ExclusiveRows.settle_poly

attribute [local irreducible] close terminal GuardImplicationTable.build in
theorem settle_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => settle p.1 p.2) (encPair C D) O := by
  let g := fst C D
  let input := (GuardImplicationTable.build_poly.comp g).prod (snd C D)
  exact terminal_poly.comp (g.prod (close_poly.comp input))

theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × System => finish p.1 p.2)
    (encPair C encSystem) O :=
  ExclusiveRows.finishWith_poly (ending := settle) settle_poly

theorem run_poly : ComputableInPolyTime run encSystem O :=
  ExclusiveRows.runWith_poly (ending := settle) settle_poly

attribute [local irreducible] MixedMasks.forms run ExclusiveRows.verdict in
theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceCode O := by
  let attempt := run_poly.comp MixedMasks.forms_poly
  have full := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    attempt ExclusiveRows.verdict_poly ((optionSome B).comp (snd TraceCode B))
  apply full.of_enc_eq
  intro p
  unfold verdict
  simp only [Function.comp_apply]
  cases run (MixedMasks.forms p.1 p.2.1 p.2.2) <;> rfl

theorem solve_poly : ComputableInPolyTime solve encProblem O :=
  ExclusiveRows.solveWith_poly (ending := verdict) verdict_poly

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSupport

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveDemandSupport (q : Dominance.Input) : Option Bool :=
  ModThreeDense.MixedMasks.Relative.DemandSupport.solve (problem q)

theorem solveDemandSupport_exact {q : Dominance.Input} {b : Bool} (hit : solveDemandSupport q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Relative.DemandSupport.solve_exact hit).trans (problem_exact q)

theorem solveDemandSupport_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveDemandSupport (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveDemandSupport_exact hit).trans (Dominance.compile_exact cs)

theorem solveDemandSupport_poly : ComputableInPolyTime solveDemandSupport Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Relative.DemandSupport.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
