import ResidualNAEQuadraticTwoSumMatchEntry
import ResidualNAEQuadraticTwoSumMatchRatesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1050000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev D := sourceCode
private abbrev I := encIntBin
private abbrev L := layoutCode
private abbrev T := encPair D I
private abbrev B := encBool
private abbrev Result := encOption B
private abbrev E := encEnergy
private abbrev S := List Coupling × List Key
private abbrev WithPlan := (S × Int) × Layout
private abbrev Ready := ((List Coupling × Layout) × List Block) × Int
private abbrev Threshold := encPair (encPair (encPair rowsCode L) blockListCode) I

private theorem profile_poly : ComputableInPolyTime (fun p : Ready =>
    reaches p.1.1.1 p.1.1.2 p.1.2 p.2) Threshold B := TwoSum.reaches_poly

private theorem after_layout_poly : ComputableInPolyTime (fun p : WithPlan =>
    reaches p.1.1.1 p.2 (blocks p.1.1.1 p.1.1.2 p.2) p.1.2) (encPair T L) B := by
  let env := fst T L
  let l := snd T L
  let tiles := blocks_poly.comp (env.fst'.prod l)
  have request : ComputableInPolyTime (fun p : WithPlan =>
    (((p.1.1.1,p.2),blocks p.1.1.1 p.1.1.2 p.2),p.1.2)) (encPair T L) Threshold :=
    (((env.fst'.fst').prod l).prod tiles).prod env.snd'
  have run := ComputableInPolyTime.comp (encMid := Threshold) profile_poly request
  exact run.of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime (fun p : S × Int => solve p.1.1 p.1.2 p.2) T Result := by
  let p := fst D I
  let guard := RootDebit.symmetric_bias_poly.comp p
  let selected := discover_poly.comp p
  let next := optionMapWithInput (f := fun (p : S × Int) (l : Layout) =>
    reaches p.1.1 l (blocks p.1.1 p.1.2 l) p.2) selected after_layout_poly
  exact guard.ite next (const none)

private theorem check_poly : ComputableInPolyTime (fun p : S => check p.1 p.2) D B := by
  let answer := solve_poly.comp ((id' (encIn := D)).prod (const (-1)))
  exact beq answer (const (encOut := Result) (some false))

theorem recognize_matching_poly : ComputableInPolyTime recognizeMatching E (encOption E) :=
  recognize_with_poly check_poly

theorem recognize_with_matching_poly : ComputableInPolyTime recognizeWithMatching E (encOption E) := by
  let someAnswer := (optionSome E).comp (snd E E)
  refine (optionElimWithInput (body := fun (_ : Energy) candidate => some candidate)
    recognize_matching_poly ExceptionSet.Joint.Uniform.recognize_uniform_poly someAnswer).of_enc_eq ?_
  intro p
  cases h : recognizeMatching p <;> simp [recognizeWithMatching,h]

#print axioms solve_poly
#print axioms recognize_matching_poly
#print axioms recognize_with_matching_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
