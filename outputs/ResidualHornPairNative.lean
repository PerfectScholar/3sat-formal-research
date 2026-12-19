import ResidualHornPairQuotient
import ResidualTwoTerminalNative
import ResidualProbeNative
import ResidualParityReachNative

/-! Charge every pair probe, representative lookup, and literal rewrite on binary names. -/
namespace CanonicalResidual.HornPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (Edge Mark encEdge encEdges encMark encMarks)

private abbrev encNames := encList encNat
private abbrev encPairNames := encPair encNat encNat
private abbrev encOffer := encPair encCNF encEdge
private abbrev encCtx := encPair encCNF encEdges
private abbrev encRoot := encPair encEdges encNat
private abbrev encAt := encPair encCNF encRoot
private abbrev encMarked := encPair encMarks encNames
private abbrev encRowLit := encPair encCtx encMark

theorem directedPair_poly :
    ComputableInPolyTime (fun p : Nat × Nat => directedPair p.1 p.2) encPairNames encEdges := by
  let u := fst encNat encNat
  let v := snd encNat encNat
  have edge (b : Bool) : ComputableInPolyTime (fun p : Nat × Nat => (p.1,p.2,b)) encPairNames encEdge :=
    u.prod (v.prod (const b))
  have run := (binary_lt' u v).ite (cons' (edge false) (cons' (edge true) (const []))) (const [])
  exact run.of_enc_eq (fun p => by by_cases h : p.1 < p.2 <;> simp [directedPair,h])

theorem pairs_poly : ComputableInPolyTime pairs encNames encEdges := by
  let enc := encPair encNames encNat
  have inner : ComputableInPolyTime (fun p : List Nat × Nat => p.1.flatMap (directedPair p.2))
      enc encEdges :=
    flatMapWithInput (fst encNames encNat)
      (directedPair_poly.comp ((fst enc encNat).snd'.prod (snd enc encNat)))
  exact flatMapWithInput id' inner

set_option maxHeartbeats 650000 in
theorem badPhase_poly (s : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Edge => badPhase p.1 p.2 s) encOffer encCNF := by
  let f := fst encCNF encEdge
  let p := snd encCNF encEdge
  have bit : ComputableInPolyTime
      (fun p : CNF Nat × Edge => SignedPropagationSubstitution.signedValue s p.2.2.2) encOffer encBool :=
    p.snd'.snd'.ite (const (!s)) (const s)
  have first := TwoTerminal.restrict_poly.comp (f.prod (p.fst'.prod (const s)))
  exact TwoTerminal.restrict_poly.comp (first.prod (p.snd'.fst'.prod (bool_not.comp bit)))

theorem detects_poly :
    ComputableInPolyTime (fun p : CNF Nat × Edge => detects p.1 p.2) encOffer encBool :=
  bool_and' ((Probe.scan_poly 0).comp (badPhase_poly false)) ((Probe.scan_poly 0).comp (badPhase_poly true))

theorem evidence_poly : ComputableInPolyTime evidence encCNF encEdges :=
  filterWithInput (pairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) detects_poly

private theorem relative_poly :
    ComputableInPolyTime (fun p : List Edge × Nat => relative p.1 p.2) encRoot encMarks :=
  ParityReach.anchored_poly.comp ((fst encEdges encNat).prod
    (cons' ((snd encEdges encNat).prod (const false)) (const [])))

private theorem covered_poly :
    ComputableInPolyTime (fun p : List Mark × Nat => covered p.1 p.2)
      (encPair encMarks encNat) encBool := by
  let ms := fst encMarks encNat
  let name := snd encMarks encNat
  exact bool_or' (contains ms (name.prod (const false))) (contains ms (name.prod (const true)))

private theorem pick_poly :
    ComputableInPolyTime (fun p : List Mark × List Nat => pick p.1 p.2) encMarked (encOption encNat) :=
  findWithInput (snd encMarks encNames)
    (covered_poly.comp ((fst encMarked encNat).fst'.prod (snd encMarked encNat)))

set_option maxHeartbeats 650000 in
theorem assignmentAt_poly :
    ComputableInPolyTime (fun p : CNF Nat × (List Edge × Nat) => assignmentAt p.1 p.2.1 p.2.2)
      encAt encMark := by
  let left := fst encCNF encRoot
  let right := snd encCNF encRoot
  have names := (CNF.computableInPolyTime_distinctVars encNat).comp left
  have marks := relative_poly.comp right
  have selected := pick_poly.comp (marks.prod names)
  have u := optionGetDWithInput selected right.snd'
  exact u.prod (contains marks (u.prod (const true)))

set_option maxHeartbeats 650000 in
private theorem rename_poly :
    ComputableInPolyTime (fun p : (CNF Nat × List Edge) × Mark =>
      SignedPropagationSubstitution.rename (assignmentAt p.1.1 p.1.2) p.2) encRowLit encMark := by
  let ctx := fst encCtx encMark
  let l := snd encCtx encMark
  have tag := assignmentAt_poly.comp (ctx.fst'.prod (ctx.snd'.prod l.fst'))
  have sign := tag.snd'.ite (bool_not.comp l.snd') l.snd'
  exact tag.fst'.prod sign

set_option maxHeartbeats 650000 in
private theorem mapped_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Edge =>
      p.1.map (fun r => r.map (SignedPropagationSubstitution.rename (assignmentAt p.1 p.2))))
      encCtx encCNF := by
  have row := mapWith (encIn := encPair encCtx encMarks) (encA := encMark) (encB := encMark)
    (encP := encCtx) rename_poly (fst encCtx encMarks) (snd encCtx encMarks)
  have rows : ComputableInPolyTime (fun p : CNF Nat × List Edge => p.1) encCtx (encList encMarks) :=
    fst encCNF encEdges
  have mapped := mapWith (encIn := encCtx) (encA := encMarks) (encB := encMarks)
    (encP := encCtx) row id' rows
  exact mapped.of_enc_eq (fun _ => rfl)

theorem tautology_poly :
    ComputableInPolyTime (SignedPropagationSubstitution.tautology (V := Nat)) encMarks encBool := by
  let r := fst encMarks encMark
  let l := snd encMarks encMark
  exact anyWithInput id' (contains r (l.fst'.prod (bool_not.comp l.snd')))

set_option maxHeartbeats 650000 in
theorem quotientWith_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Edge =>
      SignedPropagationSubstitution.rewrite (assignmentAt p.1 p.2) p.1) encCtx encCNF := by
  have keep : ComputableInPolyTime
      (fun f : CNF Nat => f.filter (fun r => !SignedPropagationSubstitution.tautology r)) encCNF encCNF := by
    change ComputableInPolyTime _ (encList encMarks) (encList encMarks)
    exact filter (bool_not.comp tautology_poly)
  have run := keep.comp mapped_poly
  exact run.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 650000 in
theorem quotient_poly : ComputableInPolyTime quotient encCNF encCNF := by
  have context : ComputableInPolyTime (fun f => (f,evidence f)) encCNF encCtx :=
    id'.prod evidence_poly
  exact (quotientWith_poly.comp context).of_enc_eq (fun _ => rfl)

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.evidence_poly
#print axioms CanonicalResidual.HornPair.quotient_poly
