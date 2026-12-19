import ResidualColourPaletteBoundaryGateWitnessClosure
import ResidualColourPaletteBoundaryGateWitnessBinaryNative
import ResidualPhaseRelativeBorderLearnNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open CanonicalResidual.ProjectionWidth.RelativeBorder.Learn (without_poly flip_poly)
open CanonicalResidual.PhaseSubclause (removeLiteral)
open Support (Bank Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1670000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev O := encOption B
private abbrev D := GuardImplicationTable.encRows
private abbrev K := GuardImplicationTable.encOracle
private abbrev A := encPair K R
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem short_poly : ComputableInPolyTime short R B :=
  unary_le' (length_list L) (const 2)

private theorem fits_poly : ComputableInPolyTime WitnessBinary.fits C B := by
  have allFit := allWithInput (test := fun (_ : CNF Nat) r => short r)
    (id' : ComputableInPolyTime id C C) (short_poly.comp (snd C R))
  exact allFit.of_enc_eq (fun _ => rfl)

private theorem binary_poly : ComputableInPolyTime binary C C :=
  filterWithInput (test := fun (_ : CNF Nat) r => short r)
    (id' : ComputableInPolyTime id C C) (short_poly.comp (snd C R))

theorem droppable_poly :
    ComputableInPolyTime (fun p : Trial × Literal Nat => droppable p.1 p.2) (encPair A L) B := by
  let job := fst A L
  let p := snd A L
  let rem := without_poly.comp (job.snd'.prod p)
  let negate := (ComputableInPolyTime.map flip_poly).comp rem
  have test := UnitConsequences.rejects_poly.comp (job.fst'.prod (cons' p negate))
  exact test.of_enc_eq (fun _ => rfl)

private theorem trim_poly : ComputableInPolyTime trim A R := by
  let row := snd K R
  have find := findWithInput (test := fun (q : Trial) l => droppable q l) row droppable_poly
  have without := without_poly.comp ((fst A L).snd'.prod (snd A L))
  have shrink := optionElimWithInput (body := fun (q : Trial) p => removeLiteral q.2 p) find row without
  have machine := (short_poly.comp row).ite row shrink
  refine machine.of_enc_eq ?_
  intro q
  by_cases h : short q.2 = true <;> simp [trim,h]

theorem step_poly : ComputableInPolyTime step C C := by
  let oracle := GuardImplicationTable.build_poly.comp binary_poly
  let whole := encPair K C
  let containing := (fst whole R).fst'
  let row := snd whole R
  have program := mapWithInput (f := fun (q : Oracle × CNF Nat) r => trim (q.1,r))
    (snd K C) (trim_poly.comp (containing.prod row))
  exact (program.comp (oracle.prod id')).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close C C :=
  (iterate_spec (encoding_length C) id' step_poly (fun (f : CNF Nat) _ g => bits g ≤ bits f)
    (fun _ => le_rfl) (fun _ _ g _ h => (step_bits g).trans h)
    (size := bits) PolyBounded.self (fun _ _ _ _ h => h)).1

private theorem verdict_poly : ComputableInPolyTime verdict C O := by
  let oracle := GuardImplicationTable.build_poly.comp binary_poly
  let later := fits_poly.ite (const (encOut := O) (some true)) (const none)
  have machine := oracle.fst'.ite (const (some false)) later
  refine machine.of_enc_eq ?_
  intro f
  by_cases bad : (GuardImplicationTable.build (binary f)).1 = true <;>
    by_cases skinny : WitnessBinary.fits f = true <;> simp [verdict,bad,skinny]

theorem decide_formula_poly : ComputableInPolyTime decideFormula C O :=
  verdict_poly.comp close_poly

private theorem orElse_poly {α : Type} {enc : α ↪ List Bool} {first second : α → Option Bool}
    (base : ComputableInPolyTime first enc O) (fallback : ComputableInPolyTime second enc O) :
    ComputableInPolyTime (fun q => (first q).orElse fun _ => second q) enc O := by
  refine (optionElimWithInput (body := fun (_ : α) b => some b) base fallback
    ((optionSome B).comp (snd enc B))).of_enc_eq ?_
  intro q
  cases first q <;> rfl

theorem decide_local_poly : ComputableInPolyTime decideLocal H O := by
  let prep := decide_formula_poly.comp WitnessBinary.formula_poly
  let narrow := fits_poly.comp (snd D C)
  have extended := orElse_poly prep WitnessBinary.decide_local_poly
  have machine := narrow.ite WitnessBinary.decide_local_poly extended
  refine machine.of_enc_eq ?_
  intro s
  by_cases h : WitnessBinary.fits s.2 = true <;> simp [decideLocal,h]

theorem direct_poly : ComputableInPolyTime direct H O := by
  let table := (fst H C).fst'
  let rows := snd H C
  have phases := mapWithInput (f := fun (s : Scope) g => decideLocal (s.1,g))
    WitnessSplit.components_poly (decide_local_poly.comp (table.prod rows))
  exact (WitnessSeparator.meet_answers_poly.comp phases).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  have machine := (fst B S).ite (const (some false)) (direct_poly.comp staged)
  exact machine.of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  exact (orElse_poly main WitnessBinary.run_bank_poly).of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessClosure
