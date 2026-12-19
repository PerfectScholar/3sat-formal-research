import ResidualPrivatePivotBinaryInterface
import ResidualCheckedBinaryInterfaceNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.PinSummary.ExteriorScope.PrivatePivotBinaryInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)
open TwoNameComponentQuotient (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
  (findSome_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev W := encPair R R
private abbrev T := encList W
private abbrev TS := encList T
private abbrev Q := encPair C K
private abbrev S := encPair K C
private abbrev Result := encOption C
private abbrev Verdict := encOption B

theorem pick_poly :
    ComputableInPolyTime (fun p : Names × CNF Nat => pick p.1 p.2) S (encOption N) := by
  let state := fst S N
  let v := snd S N
  let allowed := bool_not.comp (contains state.fst' v)
  let localFit := SinglePairPivot.eligible_poly.comp (state.snd'.prod v)
  exact findWithInput (test := fun (p : Names × CNF Nat) v => eligible p.1 p.2 v)
    ((CNF.computableInPolyTime_vars N).comp (snd K C)) (bool_and' allowed localFit)

theorem reduce_poly :
    ComputableInPolyTime (fun p : Names × CNF Nat => reduce p.1 p.2) S C :=
  optionElimWithInput (body := fun (p : Names × CNF Nat) v => BoundedPivot.output (p.2,v))
    pick_poly (snd K C) (BoundedPivot.output_poly.comp ((fst S N).snd'.prod (snd S N)))

theorem saturate_poly : ComputableInPolyTime saturate Q C := by
  exact (iterateWith_spec (snd C K) ((length_list R).comp (fst C K)) (fst C K) reduce_poly
    (fun q _ g => (C g).length ≤ (C q.1).length) (fun _ => le_rfl)
    (fun q _ g _ ok => (reduce_encoding q.2 g).trans ok) PolyBounded.self
    (fun q _ g _ ok => ok.trans (by rw [length_encPair]; omega))).1

theorem blocks_poly : ComputableInPolyTime blocks Q TS :=
  GuardComponents.splitComponents_poly.comp GuardComponents.splitRows_poly

theorem raw_poly : ComputableInPolyTime raw T C :=
  map (listAppend' (fst R R) (snd R R))

theorem binary_poly : ComputableInPolyTime binary T B := by
  let test := unary_le' ((length_list BatchBinary.encLit).comp (snd C R)) (const 2)
  have checked : ComputableInPolyTime (fun f : CNF Nat => f.all (fun r => decide (r.length ≤ 2))) C B :=
    allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 2)) id' test
  exact checked.comp raw_poly

theorem billed_poly : ComputableInPolyTime billed TS N :=
  binary_sum.comp (map (binary_poly.ite (const 0) CheckedBinaryInterface.cost_poly))

theorem report_poly :
    ComputableInPolyTime (fun p : Nat × Block => report p.1 p.2) (encPair U T) Result :=
  (binary_poly.comp (snd U T)).ite ((optionSome C).comp (raw_poly.comp (snd U T)))
    CheckedBinaryInterface.checked_poly

private abbrev CompileInput := encPair U TS
private abbrev Task := encPair U C
private abbrev QueryTask := encPair U Q

theorem compile_poly :
    ComputableInPolyTime (fun p : Nat × Query => compile p.1 p.2) QueryTask Result := by
  let bs := snd U TS
  let fits := binary_le' (billed_poly.comp bs) (unary_to_binary.comp (fst U TS))
  let plans := mapWithInput (f := fun (p : Nat × List Block) b => report p.1 b) bs
    (report_poly.comp ((fst CompileInput T).fst'.prod (snd CompileInput T)))
  let assembled := CheckedBinaryInterface.combine_poly.comp plans
  let input := (fst U Q).prod (blocks_poly.comp (snd U Q))
  exact ((fits.ite assembled (const none)).comp input).of_enc_eq (fun p => by
    simp only [compile,Function.comp_apply,decide_eq_true_eq])

theorem prepare_poly :
    ComputableInPolyTime (fun p : (Nat × CNF Nat) × Names => prepare p.1.1 (p.1.2,p.2))
      (encPair Task K) Result := by
  let cut := snd Task K
  let q := (fst Task K).snd'.prod cut
  exact compile_poly.comp ((fst Task K).fst'.prod ((saturate_poly.comp q).prod cut))

theorem locate_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => locate p.1 p.2) Task Result :=
  findSome_poly (BinaryComponentInterface.candidates_poly.comp (snd U C)) prepare_poly

attribute [local irreducible] locate CheckedBinaryInterface.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  have run := optionElimWithInput (body := fun (_ : Nat × CNF Nat) g => some (TwoSAT.solve g))
    locate_poly CheckedBinaryInterface.solve_with_poly
    ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd Task C)))
  exact run.of_enc_eq (fun p => by cases h : locate p.1 p.2 <;> simp [solveWith,h])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (CheckedBinaryInterface.budget f,f)
  have packed : ComputableInPolyTime pack C Task := CheckedBinaryInterface.budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {answer : Bool} (hit : solve f = some answer) :
    answer = true ↔ f.Satisfiable := solve_with_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.PrivatePivotBinaryInterface
