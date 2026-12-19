import ResidualAffineObservationRankPrivateGroupPhases

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn)
open AffineClauseLearning (pin pin_poly)
open AffineClauseVolume (Query)
open PrivateGroupMass (remainder dropGroup)
open ClosedComponentSqueeze (assignments assignments_poly assignments_of_fits)

set_option maxHeartbeats 500000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev P := encPair (encPair G K) C
private abbrev W := encList B
private abbrev WS := encList W
private abbrev PW := encPair P W
private abbrev T := encPair G B
private abbrev TS := encList T
private abbrev O := encOption B

private theorem fit_poly (cap : Nat) :
    ComputableInPolyTime (fun ns : List Nat => decide (ns.length ≤ cap)) K B :=
  unary_le' (length_list N) (const (encOut := U) cap)

theorem words_poly (cap : Nat) : ComputableInPolyTime (words cap) K WS := by
  apply ((fit_poly cap).ite (assignments_poly cap) (const [])).of_enc_eq
  intro ns
  by_cases fits : ns.length ≤ cap
  · simp [words,fits,assignments_of_fits fits]
  · simp [words,fits]

theorem basis_poly : ComputableInPolyTime basis P K := by
  let board := (fst (encPair G K) C).fst'
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd (encPair G K) C)
  have args : ComputableInPolyTime (fun p : Input => (p.1.1,p.2.distinctVars)) P (encPair G K) :=
    board.prod names
  exact (Conditioned.cutBasis_poly.comp args).of_enc_eq (fun _ => rfl)

theorem phase_poly : ComputableInPolyTime (fun p : Input × List Bool => phase p.1 p.2) PW G := by
  let ctx := fst P W
  let branch := (ctx.fst'.fst'.prod ctx.snd').prod (basis_poly.comp ctx)
  exact (fst G C).comp (condition_poly.comp (branch.prod (snd P W)))

theorem phaseAccept_poly :
    ComputableInPolyTime (fun p : Equations × CNF Nat => phaseAccept p.1 p.2) Q B := by
  let row := encPair Q R
  let choice := encPair row L
  have test : ComputableInPolyTime (fun p : ((Equations × CNF Nat) × Clause Nat) × Literal Nat =>
      XORSAT.solve (pin p.2 :: p.1.1.1)) choice B :=
    XORSAT.computableInPolyTime_solve.comp (cons' (pin_poly.comp (snd row L)) (fst row L).fst'.fst')
  have any := anyWithInput (test := fun (p : (Equations × CNF Nat) × Clause Nat) l =>
      XORSAT.solve (pin l :: p.1.1)) (snd Q R) test
  exact allWithInput (test := fun (p : Equations × CNF Nat) c => c.any fun l =>
    XORSAT.solve (pin l :: p.1)) (snd G C) any

theorem tag_poly : ComputableInPolyTime (fun p : Input × List Bool => tag p.1 p.2) PW T := by
  let board := snd PW G
  let context := (fst PW G).fst'
  let imageProgram := image_poly.comp (board.prod context.fst'.snd')
  let accept := phaseAccept_poly.comp (board.prod context.snd')
  have cached : ComputableInPolyTime (fun p : Input × List Bool => (p,phase p.1 p.2)) PW (encPair PW G) :=
    (id' (encIn := PW)).prod phase_poly
  exact ((imageProgram.prod accept).comp cached).of_enc_eq (fun _ => rfl)

theorem tags_poly (cap : Nat) : ComputableInPolyTime (tags cap) P TS := by
  unfold tags
  exact mapWithInput (f := tag) ((words_poly cap).comp basis_poly) tag_poly

theorem overlaps_poly :
    ComputableInPolyTime (fun p : Tag × Tag => overlaps p.1 p.2) (encPair T T) B :=
  XORSAT.computableInPolyTime_solve.comp (listAppend' (fst T T).fst' (snd T T).fst')

theorem hasRepair_poly :
    ComputableInPolyTime (fun p : List Tag × Tag => hasRepair p.1 p.2) (encPair TS T) B := by
  let ctx := encPair TS T
  let test := overlaps_poly.comp ((fst ctx T).snd'.prod (snd ctx T))
  exact anyWithInput (test := fun (p : List Tag × Tag) s => overlaps p.2 s) (fst TS T) test

theorem blockerIn_poly : ComputableInPolyTime blockerIn TS B := by
  let ctx := encPair TS TS
  let base := fst TS TS
  let candidate := snd ctx T
  let good := (fst ctx T).snd'
  let live := XORSAT.computableInPolyTime_solve.comp candidate.fst'
  let cover := hasRepair_poly.comp (good.prod candidate)
  let test := bool_and' (bool_and' (bool_not.comp candidate.snd') live) (bool_not.comp cover)
  let any := anyWithInput (test := fun (p : List Tag × List Tag) (r : Tag) =>
    (!r.2 && XORSAT.solve r.1) && !hasRepair p.2 r) base test
  let retain := filterWithInput (test := fun (_ : List Tag) r => r.2) id' (snd TS T).snd'
  exact any.comp (id'.prod retain)

attribute [local irreducible] basis blockerIn tags in
theorem decideBlock_poly (cap : Nat) : ComputableInPolyTime (decideBlock cap) P O := by
  let run := ((fit_poly cap).comp basis_poly).ite
    ((optionSome B).comp (blockerIn_poly.comp (tags_poly cap))) (const none)
  exact run.of_enc_eq (fun p => by simp [decideBlock])

theorem eligible_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => eligible cap p.1 p.2) QG B := by
  let q := fst Q C
  let g := snd Q C
  let outside := (CNF.computableInPolyTime_distinctVars N).comp (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact beq ((decideBlock_poly cap).comp ((q.fst'.prod outside).prod g)) (const (some false))

theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => offer cap p.1 p.2) QG (encOption Q) := by
  let q := fst Q C
  let g := snd Q C
  let smaller := q.fst'.prod (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact (eligible_poly cap).ite ((optionSome Q).comp smaller) (const none)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases

