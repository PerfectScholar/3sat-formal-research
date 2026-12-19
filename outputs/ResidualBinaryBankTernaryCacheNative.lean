import ResidualBinaryBankTernaryCacheDecision

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedInputResolution (opposite without)
open PairProjection (Input encInput)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N R
private abbrev Es := encList E
private abbrev P := encPair N N
private abbrev X := encInput
private abbrev Y := encPair Es X
private abbrev O := encOption B

theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem without_poly : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => without p.2 p.1)
    (encPair R L) R := by
  let data := encPair R L
  let wanted := (fst data L).snd'
  exact filterWithInput (test := fun (p : Clause Nat × Literal Nat) l => l != p.2)
    (fst R L) (bool_not.comp (beq (snd data L) wanted))

private theorem mate_poly : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => mate p.1 p.2)
    (encPair R L) R :=
  cons' (opposite_poly.comp (snd R L)) without_poly

private theorem hasMate_poly : ComputableInPolyTime
    (fun p : CNF Nat × (Clause Nat × Literal Nat) => hasMate p.1 p.2.1 p.2.2)
    (encPair C (encPair R L)) B := by
  let K := encPair C (encPair R L)
  let V := encPair K R
  let ctx := fst V L
  have containsLit := contains (ctx.snd') (snd V L)
  have containsMate : ComputableInPolyTime (fun p : (CNF Nat × (Clause Nat × Literal Nat)) × Clause Nat =>
      (mate p.1.2.1 p.1.2.2).all (fun l => p.2.contains l)) V B :=
    allWithInput
      (test := fun (p : (CNF Nat × (Clause Nat × Literal Nat)) × Clause Nat) l => p.2.contains l)
      (mate_poly.comp (fst K R).snd') containsLit
  exact anyWithInput (test := fun (p : CNF Nat × (Clause Nat × Literal Nat)) (s : Clause Nat) =>
    (mate p.2.1 p.2.2).all (fun l => s.contains l))
    (fst C (encPair R L)) containsMate

theorem rowEvidence_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => rowEvidence p.1 p.2)
    (encPair C R) Es := by
  let K := encPair C R
  let X := fst K L
  let l := snd K L
  let makeArgs := X.snd'.prod l
  let qualifies := hasMate_poly.comp (X.fst'.prod makeArgs)
  let filtered := filterWithInput (test := fun (p : CNF Nat × Clause Nat) l => hasMate p.1 p.2 l)
    (snd C R) qualifies
  let pack := l.fst'.prod (without_poly.comp makeArgs)
  exact mapWithInput (f := fun (p : CNF Nat × Clause Nat) l => (l.1,without l p.2)) filtered pack

theorem catalogue_poly : ComputableInPolyTime catalogue C Es :=
  flatMapWithInput (f := rowEvidence) id' rowEvidence_poly

theorem touches_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Clause Nat =>
    PairProjection.touches p.1 p.2) (encPair P R) B := by
  let K := encPair P R
  let ends := (fst K L).fst'
  let name := (snd K L).fst'
  exact anyWithInput (snd P R) (bool_or' (beq name ends.fst') (beq name ends.snd'))

theorem exterior_poly : ComputableInPolyTime (fun p : List Evidence × (Nat × Nat) => exterior p.1 p.2)
    (encPair Es P) C := by
  let K := encPair Es P
  let ends := (fst K E).snd'
  let item := snd K E
  let touch := touches_poly.comp (ends.prod item.snd')
  let pivot := bool_or' (beq item.fst' ends.fst') (beq item.fst' ends.snd')
  let selected := filterWithInput (test := fun (p : List Evidence × (Nat × Nat)) e => survives p.2 e)
    (fst Es P) (bool_not.comp (bool_or' pivot touch))
  exact (map (snd N R)).comp selected

theorem banksWith_poly : ComputableInPolyTime (fun p : List Evidence × Input => banksWith p.1 p.2)
    Y (encList C) := by
  let ex := exterior_poly.comp ((fst Es X).prod (snd Es X).snd')
  let localBanks := JointPivot.pool_poly.comp (snd Es X)
  let K := encPair C (encList C)
  let prep := mapWithInput (f := fun (p : CNF Nat × Banks) g => p.1 ++ g) (snd C (encList C))
    (listAppend' (fst K C).fst' (snd K C))
  exact prep.comp (ex.prod localBanks)

theorem decideWith_poly : ComputableInPolyTime (fun p : List Evidence × Input => decideWith p.1 p.2) Y O := by
  let checks := summary_poly.comp banksWith_poly
  let result := finish_poly.comp ((fst Y C).snd'.prod (snd Y C))
  let machine := optionElimWithInput (body := fun (p : List Evidence × Input) g =>
    TwoTerminal.finishBinary (finish p.2 g)) checks (const (encOut := O) none)
    (TwoTerminal.finishBinary_poly.comp result)
  exact machine.of_enc_eq (fun p => by
    simp only [decideWith,Function.comp_apply]
    cases summary (banksWith p.1 p.2) <;> rfl)

attribute [local irreducible] decideWith in
theorem scanWith_poly : ComputableInPolyTime (fun p : CNF Nat × List Evidence => scanWith p.1 p.2)
    (encPair C Es) O := by
  let K := encPair C Es
  have choices : ComputableInPolyTime (fun p : CNF Nat × List Evidence => PairUniversalErase.pairs p.1)
      K (encList P) := PairUniversalErase.pairs_poly.comp (fst C Es)
  let data := fst K P
  have arrange : ComputableInPolyTime (fun p : (CNF Nat × List Evidence) × (Nat × Nat) =>
      (p.1.2,(p.1.1,p.2))) (encPair K P) Y :=
    data.snd'.prod (data.fst'.prod (snd K P))
  have test : ComputableInPolyTime (fun p : (CNF Nat × List Evidence) × (Nat × Nat) =>
      decideWith p.1.2 (p.1.1,p.2)) (encPair K P) O := decideWith_poly.comp arrange
  exact findSome_poly (encA := P) (encO := B) (offer := fun p ends => decideWith p.2 (p.1,ends)) choices test

theorem sharedSolve_poly : ComputableInPolyTime sharedSolve C O := by
  let shared := scanWith_poly.comp (id'.prod catalogue_poly)
  let run := CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly TwoTerminal.finishBinary_poly shared
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite run LearnedFrame.solve_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs (sharedSolve sharedSolve_same sharedSolve_poly)

set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime

def probeSharedFrame (f : ParityCNF) : Option Bool := (reduce f).bind sharedSolve

theorem probeSharedFrame_same (f : ParityCNF) : probeSharedFrame f = probeLearnedFrame f := by
  unfold probeSharedFrame probeLearnedFrame
  rw [show sharedSolve = CanonicalResidual.BinaryBankHull.LearnedFrame.solve from funext sharedSolve_same]

theorem probeSharedFrame_exact {f : ParityCNF} {b : Bool} (hit : probeSharedFrame f = some b) :
    b = true ↔ ∃ a, parityEval f a = true :=
  probeLearnedFrame_exact ((probeSharedFrame_same f).symm.trans hit)

theorem probeSharedFrame_poly :
    ComputableInPolyTime probeSharedFrame encParityCNF (encOption encBool) := by
  let machine := optionElimWithInput (body := fun (_ : ParityCNF) q => sharedSolve q)
    reduce_poly (const (encOut := encOption encBool) none)
    (sharedSolve_poly.comp (snd encParityCNF encCNF))
  exact machine.of_enc_eq (fun f => by unfold probeSharedFrame; cases reduce f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
