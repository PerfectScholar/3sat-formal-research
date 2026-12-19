import ResidualAffineObservationRankPrivateGroupPhaseQuotientSolve
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineClauseVolume (Query)
open PrivateGroupMass (directions remainder dropGroup)
open SameScopeTrim (value_poly)

set_option maxHeartbeats 620000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev P := encPair (encPair G K) C
private abbrev W := encList B
private abbrev M := encPair W B
private abbrev MS := encList M
private abbrev Fmt := encPair (encPair Q K) G
private abbrev FW := encPair Fmt W
private abbrev O := encOption B

theorem rows_poly :
    ComputableInPolyTime (fun p : (Equations × List Nat) × List Nat => rows p.1.1 p.1.2 p.2)
      (encPair (encPair G K) K) G := by
  let source := encPair (encPair G K) K
  let dir := PrivateGroupMass.directions_poly.comp (fst (encPair G K) K)
  let names := snd (encPair G K) K
  have inputs : ComputableInPolyTime (fun p : (Equations × List Nat) × List Nat =>
      (directions p.1.1 p.1.2,p.2)) source (encPair G K) := dir.prod names
  let lifted := image_poly.comp inputs
  exact (AffineRelativeBasis.select_poly.comp ((const (encIn := source) ([] : Equations)).prod lifted)).of_enc_eq
    (fun _ => rfl)

theorem prepare_poly : ComputableInPolyTime prepare P Fmt := by
  let ready := encPair P K
  let p := fst P K
  let names := snd P K
  let group := p.fst'.fst'.prod p.snd'
  let keyRows := rows_poly.comp (p.fst'.prod names)
  have build : ComputableInPolyTime (fun z : Input × List Nat =>
      (((z.1.1.1,z.1.2),z.2),rows z.1.1.1 z.1.1.2 z.2)) ready Fmt :=
    (group.prod names).prod keyRows
  exact (build.comp ((id' (encIn := P)).prod Phases.basis_poly)).of_enc_eq (fun _ => rfl)

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop

theorem signature_poly :
    ComputableInPolyTime (fun p : (Equations × List Nat) × List Bool => signature p.1.1 p.1.2 p.2)
      (encPair (encPair G K) W) W := by
  let args := encPair (encPair G K) W
  let ctx := encPair args E
  let entry := fst args E
  let lookup := value_poly.comp (((fst ctx N).fst'.fst'.snd'.prod (fst ctx N).fst'.snd').prod (snd ctx N))
  let vals := mapWithInput (f := fun (p : ((Equations × List Nat) × List Bool) × Eqn) v =>
    SameScopeTrim.value p.1.1.2 p.1.2 v) (vars_poly.comp (snd args E)) lookup
  let one := CanonicalResidual.ColourApexFold.SignedPairs.sum_bool_poly.comp vals
  unfold signature readRows
  exact mapWithInput (f := fun (p : (Equations × List Nat) × List Bool) (e : Eqn) =>
    (e.vars.map (SameScopeTrim.value p.1.2 p.2)).sum) (fst (encPair G K) W).fst' one

theorem mark_poly :
    ComputableInPolyTime (fun p : Frame × List Bool => mark p.1 p.2) FW M := by
  let f := fst Fmt W
  let w := snd Fmt W
  let cond := Conditioned.condition_poly.comp (f.fst'.prod w)
  let label := signature_poly.comp ((f.snd'.prod f.fst'.snd').prod w)
  exact (label.prod (Phases.phaseAccept_poly.comp cond)).of_enc_eq (fun _ => rfl)

theorem marks_poly (cap : Nat) :
    ComputableInPolyTime (marks cap) Fmt MS := by
  unfold marks
  exact mapWithInput (f := mark)
    ((Phases.words_poly cap).comp (fst (encPair Q K) G).snd') mark_poly

private theorem headBit_poly : ComputableInPolyTime headBit M B :=
  (headD (encA := B) (encL := W) false).comp (fst W B)

private theorem strip_poly : ComputableInPolyTime strip M M :=
  ((listTail B).comp (fst W B)).prod (snd W B)

theorem splitKeys_poly (flag : Bool) :
    ComputableInPolyTime (splitKeys flag) MS MS := by
  have keep : ComputableInPolyTime (fun r : Mark => headBit r == flag) M B :=
    beq headBit_poly (const flag)
  exact (map strip_poly).comp (filter keep)

theorem missingKeys_poly (depth : Nat) : ComputableInPolyTime (missingKeys depth) MS B := by
  induction depth with
  | zero =>
    let empty := listIsEmpty' M
    let good := anyWithInput (test := fun (_ : List Mark) (r : Mark) => r.2) id' (snd MS M).snd'
    exact bool_and' (bool_not.comp empty) (bool_not.comp good)
  | succ n ih =>
    let no := ih.comp (splitKeys_poly false)
    let yes := ih.comp (splitKeys_poly true)
    exact (listIsEmpty' M).ite (const false) (bool_or' no yes)

theorem blocker_poly (cap : Nat) : ComputableInPolyTime (blocker cap) P B := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst (encPair G K) C).fst'
  exact bool_and' live ((missingKeys_poly cap).comp ((marks_poly cap).comp prepare_poly))

attribute [local irreducible] Phases.basis blocker in
theorem decideBlock_poly (cap : Nat) : ComputableInPolyTime (decideBlock cap) P O := by
  let room := unary_le' ((length_list N).comp Phases.basis_poly) (const (encOut := U) cap)
  exact (room.ite ((optionSome B).comp (blocker_poly cap)) (const none)).of_enc_eq
    (fun p => by simp [decideBlock])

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

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient

