import ResidualTernaryPairEvidence
import ResidualParityDiscoveryNative

/-! Charge collection, corroboration, rejection and every attempted polarity anchor. -/
namespace CanonicalResidual.TernaryPairEvidence

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (Mark Edge encMark encMarks encEdge encEdges)

private abbrev encWitness := encPair encEdge encNat
private abbrev encWitnesses := encList encWitness
private abbrev encPairMark := encPair encMark encMark
private abbrev encThree := encPair encMark encPairMark
private abbrev encFirst := encPair encMarks encMark
private abbrev encSecond := encPair encFirst encMark
private abbrev encThird := encPair encSecond encMark
private abbrev encCheck := encPair encWitnesses encWitness
private abbrev encWitnessPair := encPair encWitness encWitness
private abbrev encCtx := encPair encCNF encEdges

private theorem observation_poly :
    ComputableInPolyTime (fun p : Mark × Mark × Mark => observation p.1 p.2.1 p.2.2)
      encThree encWitnesses := by
  let a := fst encMark encPairMark
  let b := (snd encMark encPairMark).fst'
  let c := (snd encMark encPairMark).snd'
  have ab := bool_not.comp (beq a.fst' b.fst')
  have ac := bool_not.comp (beq a.fst' c.fst')
  have bc := bool_not.comp (beq b.fst' c.fst')
  have bit := bool_xor.comp (a.snd'.prod b.snd')
  have one := (a.fst'.prod (b.fst'.prod bit)).prod c.fst'
  exact (bool_and' (bool_and' ab ac) bc).ite (cons' one (const [])) (const [])

set_option maxHeartbeats 750000 in
private theorem rowWitnesses_poly : ComputableInPolyTime rowWitnesses encMarks encWitnesses := by
  let context := fst encSecond encMark
  have inputs : ComputableInPolyTime (fun p : ((Clause Nat × Mark) × Mark) × Mark =>
      (p.1.1.2,p.1.2,p.2)) encThird encThree :=
    context.fst'.snd'.prod (context.snd'.prod (snd encSecond encMark))
  have third : ComputableInPolyTime (fun p : (Clause Nat × Mark) × Mark =>
      p.1.1.flatMap (observation p.1.2 p.2)) encSecond encWitnesses :=
    flatMapWithInput (fst encFirst encMark).fst' (observation_poly.comp inputs)
  have second : ComputableInPolyTime (fun p : Clause Nat × Mark =>
      p.1.flatMap (fun b => p.1.flatMap (observation p.2 b))) encFirst encWitnesses :=
    flatMapWithInput (fst encMarks encMark) third
  have first : ComputableInPolyTime (fun r : Clause Nat =>
      r.flatMap (fun a => r.flatMap (fun b => r.flatMap (observation a b)))) encMarks encWitnesses :=
    flatMapWithInput id' second
  have len : ComputableInPolyTime (fun r : Clause Nat => r.length == 3) encMarks encBool :=
    (decide_eq' (length_list encMark) (const (encOut := encUnary) 3)).of_enc_eq
      (fun r => congrArg encBool (by by_cases h : r.length = 3 <;> simp [h]))
  exact len.ite first (const [])

theorem witnesses_poly : ComputableInPolyTime witnesses encCNF encWitnesses :=
  flatMapWithInput (encIn := encCNF) (encA := encMarks) (encB := encWitness)
    (f := fun _ r => rowWitnesses r) id' (rowWitnesses_poly.comp (snd encCNF encMarks))

private theorem otherTail_poly :
    ComputableInPolyTime (fun p : Witness × Witness => otherTail p.1 p.2) encWitnessPair encBool := by
  let w := fst encWitness encWitness
  let t := snd encWitness encWitness
  exact bool_and' (beq t.fst' w.fst') (bool_not.comp (beq t.snd' w.snd'))

private theorem opposite_poly :
    ComputableInPolyTime (fun p : Witness × Witness => opposite p.1 p.2) encWitnessPair encBool := by
  let w := (fst encWitness encWitness).fst'
  let t := (snd encWitness encWitness).fst'
  exact bool_and' (bool_and' (beq t.fst' w.fst') (beq t.snd'.fst' w.snd'.fst'))
    (bool_not.comp (beq t.snd'.snd' w.snd'.snd'))

private theorem agrees_poly :
    ComputableInPolyTime (fun p : List Witness × Witness => agrees p.1 p.2) encCheck encBool := by
  let ws := fst encWitnesses encWitness
  let query := (fst encCheck encWitness).snd'.prod (snd encCheck encWitness)
  have confirm : ComputableInPolyTime (fun p : List Witness × Witness => p.1.any (otherTail p.2))
      encCheck encBool := anyWithInput ws (otherTail_poly.comp query)
  have oppose : ComputableInPolyTime (fun p : List Witness × Witness => p.1.any (opposite p.2))
      encCheck encBool := anyWithInput ws (opposite_poly.comp query)
  exact bool_and' confirm (bool_not.comp oppose)

theorem evidence_poly : ComputableInPolyTime evidence encCNF encEdges := by
  have keep : ComputableInPolyTime (fun ws : List Witness => ws.filter (agrees ws))
      encWitnesses encWitnesses := filterWithInput id' agrees_poly
  exact (map (fst encEdge encNat)).comp (keep.comp witnesses_poly)

theorem discover_poly : ComputableInPolyTime discover encCNF (encOption encCNF) := by
  have run := optionElimWithInput (body := ParityReach.offer)
    ParityReach.anchor_poly (const none) ParityReach.offer_poly
  have offerInput : ComputableInPolyTime (fun f : CNF Nat => (f,evidence f)) encCNF encCtx :=
    id'.prod evidence_poly
  refine (run.comp offerInput).of_enc_eq ?_
  intro f
  change (encOption encCNF) ((ParityReach.anchor (f,evidence f)).bind (ParityReach.offer (f,evidence f))) =
    (encOption encCNF) ((ParityReach.anchor (f,evidence f)).elim none (ParityReach.offer (f,evidence f)))
  cases ParityReach.anchor (f,evidence f) <;> rfl

end CanonicalResidual.TernaryPairEvidence

#print axioms CanonicalResidual.TernaryPairEvidence.discover_poly
