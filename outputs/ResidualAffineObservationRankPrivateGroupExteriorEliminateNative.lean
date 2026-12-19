import ResidualAffineObservationRankPrivateGroupExteriorEliminateSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Query deny deny_poly)
open PrivateRank (Tests Denials)
open Phases (Input)

set_option maxHeartbeats 720000
set_option maxRecDepth 17400
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := encList (encPair N B)
private abbrev CS := encList C
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev P := encPair (encPair G K) C
private abbrev Fmt := encPair Q K
private abbrev Ds := encList G
private abbrev Ts := encList Ds
private abbrev Ctx := encPair P (encPair CS C)
private abbrev Pr := encPair G Ds

theorem joinDenials_poly (depth : Nat) : ComputableInPolyTime (joinDenials depth) Ts Ds := by
  induction depth with
  | zero =>
    exact (listIsEmpty' Ds).ite (const ([[]] : Denials)) (const [])
  | succ d ih =>
    let pairs := encPair Ds Ds
    let withHead := encPair pairs G
    let lhs := (fst withHead G).snd'
    let rhs := snd withHead G
    let join := mapWithInput (f := fun (p : (Denials × Denials) × Equations) e => p.2 ++ e)
      (fst pairs G).snd' (listAppend' lhs rhs)
    let combined := flatMapWithInput (f := fun (p : Denials × Denials) D => p.2.map (D ++ ·))
      (fst Ds Ds) join
    let head := headD (encA := Ds) (encL := Ts) ([] : Denials)
    let rest := ih.comp (listTail Ds)
    exact (listIsEmpty' Ds).ite (const ([[]] : Denials)) (combined.comp (head.prod rest))

theorem partDenials_poly (cap : Nat) : ComputableInPolyTime (partDenials cap) P Ds :=
  (joinDenials_poly (2^cap)).comp ((PrivateRank.tests_poly cap).comp PrivateRank.frame_poly)

theorem partRegions_poly (cap : Nat) : ComputableInPolyTime (partRegions cap) P Ds := by
  let input := fst P G
  let board := listAppend' input.fst'.fst' (snd P G)
  let projected := image_poly.comp (board.prod input.fst'.snd')
  exact mapWithInput (f := fun (p : Input) D => image (p.1.1 ++ D) p.1.2)
    (partDenials_poly cap) projected

theorem describe_poly :
    ComputableInPolyTime (fun p : Query × CNF Nat => describe p.1 p.2) QG Ctx := by
  let q := fst Q C
  let g := snd Q C
  let rest := PrivateGroupMass.remainder_poly.comp (q.snd'.prod g)
  let withRest := fst QG C
  let retained := snd QG C
  let exterior := (CNF.computableInPolyTime_distinctVars N).comp retained
  have parameter : ComputableInPolyTime (fun p : (Query × CNF Nat) × CNF Nat =>
      ((p.1.1.1,p.2.distinctVars),p.1.2)) (encPair QG C) P :=
    (withRest.fst'.fst'.prod exterior).prod withRest.snd'
  exact (parameter.prod ((PrivateRank.Components.parts_poly.comp parameter).prod retained)).comp (id'.prod rest)

theorem ready_poly (cap : Nat) : ComputableInPolyTime (ready cap) Ctx B := by
  let c := fst Ctx C
  let g := snd Ctx C
  let frames := PrivateRank.frame_poly.comp (c.fst'.fst'.prod g)
  let count := (length_list N).comp ((snd Q K).comp frames)
  let fit := unary_le' count (const (encOut := U) cap)
  exact allWithInput (test := fun (c : Context) g => decide ((PrivateRank.frame (c.1.1,g)).2.length ≤ cap))
    (snd P (encPair CS C)).fst' fit

theorem exclusions_poly (cap : Nat) : ComputableInPolyTime (exclusions cap) Ctx Ds := by
  let c := fst Ctx C
  let g := snd Ctx C
  let project := (partRegions_poly cap).comp (c.fst'.fst'.prod g)
  let blocks := flatMapWithInput (f := fun (c : Context) g => partRegions cap (c.1.1,g))
    (snd P (encPair CS C)).fst' project
  let kept := (map deny_poly).comp (snd P (encPair CS C)).snd'
  exact (AutarkyProfile.dedup_poly G).comp (listAppend' blocks kept)

theorem presentation_poly (cap : Nat) : ComputableInPolyTime (presentation cap) Ctx Pr :=
  (image_poly.comp (fst P (encPair CS C)).fst').prod (exclusions_poly cap)

attribute [local irreducible] describe ready presentation Readings.compile in
theorem reduce_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => reduce cap p.1 p.2) QG (encOption Q) := by
  let check := contains (fst QG R).fst'.snd' (snd QG R)
  let sub := allWithInput (test := fun (p : Query × CNF Nat) (c : Clause Nat) => p.1.2.contains c)
    (snd Q C) check
  let old := fst QG Ctx
  let context := snd QG Ctx
  let guard := bool_and' (sub.comp old) ((ready_poly cap).comp context)
  let assembled := (optionSome Q).comp (Readings.compile_poly.comp ((presentation_poly cap).comp context))
  exact ((guard.ite assembled (const none)).comp ((id' (encIn := QG)).prod describe_poly)).of_enc_eq
    (fun _ => rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate

