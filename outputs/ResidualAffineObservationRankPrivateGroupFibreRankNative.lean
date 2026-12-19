import ResidualAffineObservationRankPrivateGroupFibreRank

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineClauseLearning (pin pin_poly)
open AffineClauseVolume (Query deny deny_poly)
open PrivateGroupMass (directions remainder dropGroup)
open Phases (Input)

set_option maxHeartbeats 680000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev W := encList B
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev P := encPair (encPair G K) C
private abbrev Fmt := encPair Q K
private abbrev FW := encPair Fmt W
private abbrev M := encPair K W
private abbrev Ds := encList G
private abbrev Ts := encList Ds
private abbrev S := encPair G Ts
private abbrev O := encOption B

theorem frame_poly : ComputableInPolyTime frame P Fmt := by
  let combined := PrivateGroupMass.directions_poly.comp (fst (encPair G K) C)
  let g := snd (encPair G K) C
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  have args : ComputableInPolyTime (fun q : Query => (q.1,q.2.distinctVars)) Q (encPair G K) :=
    (fst G C).prod names
  let localBasis := Conditioned.cutBasis_poly.comp args
  exact (((id' (encIn := Q)).prod localBasis).comp (combined.prod g)).of_enc_eq (fun _ => rfl)

theorem phaseValue_poly :
    ComputableInPolyTime (fun p : Equations × Nat => phaseValue p.1 p.2) (encPair G N) B :=
  XORSAT.computableInPolyTime_solve.comp
    (cons' (pin_poly.comp ((snd G N).prod (const true))) (fst G N))

theorem phaseMask_poly : ComputableInPolyTime (fun p : Frame × List Bool => phaseMask p.1 p.2) FW M := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst Fmt W).fst'.snd'
  let board := (fst G C).comp Conditioned.condition_poly
  let bit := phaseValue_poly.comp ((board.comp (fst FW N)).prod (snd FW N))
  have values := mapWithInput (f := fun (p : Frame × List Bool) v =>
    phaseValue (phaseBoard p.1.1 p.1.2 p.2) v) names bit
  exact names.prod values

theorem shift_poly : ComputableInPolyTime (fun p : Mask × Literal Nat => shift p.1 p.2) (encPair M L) L := by
  let lit := snd M L
  let bit := SameScopeTrim.value_poly.comp ((fst M L).prod lit.fst')
  exact lit.fst'.prod (bool_xor.comp (lit.snd'.prod bit))

private theorem shiftClause_poly :
    ComputableInPolyTime (fun p : Mask × Clause Nat => p.2.map (shift p.1)) (encPair M R) R := by
  let ctx := encPair M R
  exact mapWithInput (f := fun (p : Mask × Clause Nat) l => shift p.1 l) (snd M R)
    (shift_poly.comp ((fst ctx L).fst'.prod (snd ctx L)))

theorem shiftedDenials_poly :
    ComputableInPolyTime (fun p : Frame × List Bool => shiftedDenials p.1 p.2) FW Ds := by
  let ctx := encPair M C
  let one := deny_poly.comp (shiftClause_poly.comp ((fst ctx R).fst'.prod (snd ctx R)))
  let all := mapWithInput (f := fun (p : Mask × CNF Nat) (c : Clause Nat) => deny (c.map (shift p.1))) (snd M C) one
  let group := (fst Fmt W).fst'.snd'
  exact ((AutarkyProfile.dedup_poly G).comp all).comp (phaseMask_poly.prod group)

theorem tests_poly (cap : Nat) : ComputableInPolyTime (tests cap) Fmt Ts := by
  let all := mapWithInput (f := shiftedDenials) ((Phases.words_poly cap).comp (snd Q K)) shiftedDenials_poly
  exact (AutarkyProfile.dedup_poly Ds).comp all

attribute [local irreducible] XORSAT.solve in
theorem search_poly (fuel : Nat) :
    ComputableInPolyTime (fun p : Equations × Tests => search fuel p.1 p.2) S B := by
  let raw := snd G Ts
  let live := XORSAT.computableInPolyTime_solve.comp (fst G Ts)
  let empty := (listIsEmpty' Ds).comp raw
  induction fuel with
  | zero => exact bool_and' empty live
  | succ k ih =>
    let board := (fst S G).fst'
    let head := (headD (encA := Ds) (encL := Ts) ([] : Denials)).comp raw
    let next := (listTail Ds).comp (fst S G).snd'
    let extend := listAppend' (snd S G) board
    let any := anyWithInput (test := fun (p : Equations × Tests) D => search k (D ++ p.1) p.2.tail) head
      (ih.comp (extend.prod next))
    exact (live.ite (empty.ite (const true) any) (const false)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] frame tests search in
theorem decideBlock_poly (cap : Nat) : ComputableInPolyTime (decideBlock cap) P O := by
  let room := unary_le' ((length_list N).comp ((snd Q K).comp frame_poly)) (const (encOut := U) cap)
  let packet := (fst (encPair G K) C).fst'.prod ((tests_poly cap).comp frame_poly)
  let solve := (optionSome B).comp ((search_poly (2^cap)).comp packet)
  exact (room.ite solve (const none)).of_enc_eq (fun _ => by simp [decideBlock])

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

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank

