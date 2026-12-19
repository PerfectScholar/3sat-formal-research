import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearProbeBatch

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (encEdge encEdges)

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev F := encForm
private abbrev T := encTriple
private abbrev Q := encPair F E

theorem body_poly : ComputableInPolyTime body F encCNF :=
  flatMapWithInput (f := fun (_ : Form) r => Anchors.rowCNF r) id'
    (Anchors.rowCNF_poly.comp (snd F T))

theorem equalityEdges_poly : ComputableInPolyTime equalityEdges F G := by
  let evidence := (HornPair.evidenceAt_poly 1).comp body_poly
  have equalBit : ComputableInPolyTime (fun e : ParityReach.Edge => !e.2.2) encEdge encBool :=
    bool_not.comp (snd N (encPair N encBool)).snd'
  have forget : ComputableInPolyTime (fun e : ParityReach.Edge => (e.1,e.2.1)) encEdge E :=
    (fst N (encPair N encBool)).prod (snd N (encPair N encBool)).fst'
  unfold equalityEdges
  exact (map forget).comp ((filter equalBit).comp evidence)

set_option maxHeartbeats 500000 in
theorem contract_poly : ComputableInPolyTime contract Q Q := by
  have learned : ComputableInPolyTime (fun p : Query => equalityEdges p.1) Q G :=
    equalityEdges_poly.comp (fst F E)
  have stage : ComputableInPolyTime (fun p : Query => (p,Batch.aliases (equalityEdges p.1))) Q (encPair Q G) :=
    id'.prod (Batch.aliases_poly.comp learned)
  exact (Batch.renameQuery_poly.comp stage).of_enc_eq (fun q => by
    simp only [contract,Function.comp_apply])

theorem decide_poly : ComputableInPolyTime decide Q (encOption encBool) := by
  unfold decide
  exact Anchors.decide_poly.comp contract_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
