import ResidualScopeGuardWitnessPropagationEnvelope
import ResidualPureSweepNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Row := encPair R R
private abbrev T := encBoard
private abbrev TC := encPair T C

private theorem exterior_poly : ComputableInPolyTime exterior T C := map (fst R R)

private theorem keep_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => PureSweep.keep p.1 p.2)
    (encPair C R) B := by
  let P := encPair C L
  have member : ComputableInPolyTime (fun p : (CNF Nat × Literal Nat) × Clause Nat => p.2.contains p.1.2)
      (encPair P R) B := PureSweep.contains_poly.comp ((snd P R).prod (fst P R).snd')
  have occurrence : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => PureSweep.occurs p.1 p.2) P B := by
    unfold PureSweep.occurs
    exact anyWithInput (test := fun (p : CNF Nat × Literal Nat) (r : Clause Nat) => r.contains p.2) (fst C L) member
  let q := fst (encPair C R) L
  let l := snd (encPair C R) L
  have opposite := l.fst'.prod (bool_not.comp l.snd')
  have test : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Literal Nat =>
      PureSweep.occurs p.1.1 (p.2.1,!p.2.2)) (encPair (encPair C R) L) B :=
    occurrence.comp (q.fst'.prod opposite)
  unfold PureSweep.keep
  exact allWithInput (test := fun (p : CNF Nat × Clause Nat) (l : Literal Nat) => PureSweep.occurs p.1 (l.1,!l.2))
    (snd C R) test

theorem clean_poly : ComputableInPolyTime clean T T := by
  let P := encPair C T
  have gc := filterWithInput (test := fun (p : CNF Nat × Board) (r : Propagation.Record) => PureSweep.keep p.1 r.1)
    (snd C T) (keep_poly.comp ((fst P Row).fst'.prod (snd P Row).fst'))
  exact gc.comp (exterior_poly.prod id')

private theorem head_poly : ComputableInPolyTime head Row B :=
  anyWithInput (test := fun (_ : Propagation.Record) (l : Literal Nat) => l.2)
    (snd R R) (snd Row L).snd'

theorem heads_poly : ComputableInPolyTime heads T C := by
  have choose := filter head_poly
  exact (AutarkyProfile.dedup_poly R).comp ((map (snd R R)).comp choose)

private theorem tests_poly : ComputableInPolyTime (fun p : Board × Clause Nat => tests p.1 p.2) (encPair T R) C := by
  let P := encPair T R
  have selected := filterWithInput (test := fun (p : Board × Clause Nat) (r : Propagation.Record) => r.2 == p.2)
    (fst T R) (beq (snd P Row).snd' (fst P Row).snd')
  exact (map (fst R R)).comp selected

private theorem short_poly : ComputableInPolyTime short C B := computableInPolyTime_all_length_le 2

theorem force_poly : ComputableInPolyTime (fun p : Board × Clause Nat => force p.1 p.2) (encPair T R) B :=
  (bool_and' short_poly (bool_not.comp TwoSAT.computableInPolyTime_solve)).comp tests_poly

private theorem demandsAt_poly : ComputableInPolyTime (fun p : Board × List Nat => demandsAt p.1 p.2)
    (encPair T Ns) C := by
  let D := encPair T Ns
  let P := encPair D Row
  have e : ComputableInPolyTime (fun p : (Board × List Nat) × Propagation.Record => Clause.eval p.1.2.contains p.2.2) P B :=
    Clause.computableInPolyTime_eval (snd D Row).snd'
      (contains (fst P N).fst'.snd' (snd P N))
  have noHead := bool_not.comp (head_poly.comp (snd D Row))
  have test : ComputableInPolyTime (fun p : (Board × List Nat) × Propagation.Record =>
      !head p.2 && !Clause.eval p.1.2.contains p.2.2) P B := bool_and' noHead (bool_not.comp e)
  have selected := filterWithInput (test := fun (p : Board × List Nat) (r : Propagation.Record) =>
    !head r && !Clause.eval p.2.contains r.2) (fst T Ns) test
  exact (map (fst R R)).comp selected

theorem demands_poly : ComputableInPolyTime (fun p : Board × CNF Nat => demands p.1 p.2) TC C :=
  demandsAt_poly.comp ((fst T C).prod (HornSAT.computableInPolyTime_forced.comp (snd T C)))

private theorem lowerRules_poly : ComputableInPolyTime lowerRules T C := by
  unfold lowerRules
  exact filterWithInput (test := force) heads_poly force_poly

theorem bounds_poly : ComputableInPolyTime bounds T (encPair C C) := by
  have lowerDemands := demands_poly.comp (id'.prod lowerRules_poly)
  have upperDemands := demands_poly.comp (id'.prod heads_poly)
  exact (lowerDemands.prod upperDemands).of_enc_eq (fun _ => rfl)

theorem decideBounds_poly : ComputableInPolyTime decideBounds (encPair C C) (encOption B) := by
  let lo := fst C C
  let hi := snd C C
  have lv := TwoSAT.computableInPolyTime_solve.comp lo
  have uv := TwoSAT.computableInPolyTime_solve.comp hi
  have low := short_poly.comp lo
  have high := short_poly.comp hi
  have equal := low.ite ((optionSome B).comp lv) (const none)
  have notEqual := (bool_and' low (bool_not.comp lv)).ite (const (encOut := encOption B) (some false))
    ((bool_and' high uv).ite (const (encOut := encOption B) (some true)) (const none))
  unfold decideBounds
  exact (beq lo hi).ite equal notEqual

theorem decideBoard_poly : ComputableInPolyTime decideBoard T (encOption B) :=
  decideBounds_poly.comp (bounds_poly.comp clean_poly)

theorem run_poly : ComputableInPolyTime run (encPair C Ns) (encOption B) := by
  have code := optionElimWithInput (body := fun (_ : Obligations.Input) b => decideBoard b) compile_poly
    (const none) (decideBoard_poly.comp (snd (encPair C Ns) T))
  exact code.of_enc_eq fun p => by cases h : compile p <;> simp [run,h]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope
