import ResidualConditionalHornGroupedAffineQuotientRecursionShared
import ResidualConditionalHornGroupedAffineQuotientHeadCoverNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev E := XORSAT.encoding
private abbrev G := encPair R C
private abbrev Gs := encList G
private abbrev Q := encPair E (encPair C Gs)
private abbrev S := encPair B C
private abbrev V := encPair R O
private abbrev Vs := encList V
private abbrev J := encPair R (encPair O C)
private abbrev Js := encList J
private abbrev A := encPair C O
private abbrev T := encList A
private abbrev Cs := encList C
private abbrev PairCNF := encPair C C

attribute [local irreducible] summary inspectBoard in
theorem classify_poly : ComputableInPolyTime classify Q Js := by
  let ctx := fst Q G
  let group := snd Q G
  let cofactor := listAppend' group.snd' ctx.snd'.fst'
  let localBoard := summary_poly.comp (ctx.fst'.prod cofactor)
  let b := snd R S
  let task := (fst R S).prod ((cofactorInspection_poly.comp b).prod b.snd')
  exact mapWithInput
    (f := fun (p : Input) (g : Group) =>
      let board := summary p.1 (g.2 ++ p.2.1)
      (g.1,inspectBoard board,board.2))
    (snd E (encPair C Gs)).snd' (task.comp (group.fst'.prod localBoard))

private theorem needsAnswer_poly : ComputableInPolyTime needsAnswer J B :=
  beq (snd R (encPair O C)).fst' (const none)

attribute [local irreducible] needsAnswer in
theorem pending_poly : ComputableInPolyTime pending Js Cs :=
  (map (snd R (encPair O C)).snd').comp (filter needsAnswer_poly)

attribute [local irreducible] pending in
theorem keys_poly : ComputableInPolyTime keys Js Cs :=
  (AutarkyProfile.dedup_poly C).comp pending_poly

attribute [local irreducible] keys in
theorem answerTable_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (answerTable ask) Js T :=
  (map (id'.prod native)).comp keys_poly

theorem lookup_poly : ComputableInPolyTime (fun p : Table × Rows => lookup p.1 p.2) (encPair T C) O := by
  let input := encPair T C
  let item := snd input A
  let key := (fst input A).snd'
  let found := findWithInput (test := fun (p : Table × Rows) e => e.1 == p.2)
    (fst T C) (beq item.fst' key)
  let answer := optionElimWithInput (body := fun (_ : Table × Rows) e => e.2) found (const none) item.snd'
  apply answer.of_enc_eq
  intro p
  unfold lookup
  cases p.1.find? (fun e => e.1 == p.2) <;> rfl

attribute [local irreducible] lookup in
theorem replay_poly : ComputableInPolyTime (fun p : Table × Job => replay p.1 p.2) (encPair T J) V := by
  let entry := snd T J
  let q := (fst T J).prod entry.snd'.snd'
  let value := orElse_poly entry.snd'.fst' (lookup_poly.comp q)
  exact entry.fst'.prod value

attribute [local irreducible] answerTable replay in
theorem batch_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (batch ask) Js Vs := by
  have all : ComputableInPolyTime (fun p : Table × Jobs => p.2.map (replay p.1))
      (encPair T Js) Vs :=
    mapWithInput (f := fun (p : Table × Jobs) e => replay p.1 e) (snd T Js)
      (replay_poly.comp ((fst (encPair T Js) J).fst'.prod (snd (encPair T Js) J)))
  exact all.comp ((answerTable_poly native).prod id')

attribute [local irreducible] batch classify in
theorem scan_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (scan ask) Q Vs :=
  (batch_poly native).comp classify_poly

attribute [local irreducible] binary agenda conclude scan in
theorem start_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (fun p : Rows × Rows => start ask p.1 p.2) PairCNF O := by
  let root := listAppend' (binary_poly.comp (fst C C)) (snd C C)
  let ready := TwoSAT.computableInPolyTime_solve.comp root
  let votes := voteConclusion_poly.comp ((scan_poly native).comp agenda_poly)
  exact ready.ite (const (some true)) votes

attribute [local irreducible] start selected in
theorem attemptWith_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (attemptWith ask) C O :=
  (computableInPolyTime_all_length_le 3).ite
    ((start_poly native).comp (id'.prod selected_poly)) (const none)

attribute [local irreducible] attemptWith in
theorem run_poly (n : Nat) : ComputableInPolyTime (run n) C O := by
  induction n with
  | zero => exact attemptWith_poly (const none)
  | succ n ih => exact attemptWith_poly ih

#print axioms classify_poly
#print axioms keys_poly
#print axioms answerTable_poly
#print axioms lookup_poly
#print axioms batch_poly
#print axioms attemptWith_poly
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared
