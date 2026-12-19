import ResidualHornPairDepthOne
import ResidualHornPairNative

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (Edge encEdge encEdges encMarks)

private abbrev encCursor := encPair encCNF encNat
private abbrev encOffer := encPair encCNF encEdge

private theorem binarySign_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => binarySign p.1 p.2 b) encCursor encBool := by
  let ctx := fst encCursor encMarks
  let row := snd encCursor encMarks
  have size : ComputableInPolyTime (fun r : Clause Nat => decide (r.length = 2)) encMarks encBool :=
    decide_eq' (length_list ParityReach.encMark) (const 2)
  have takes := contains row (ctx.snd'.prod (const b))
  have rejects := contains row (ctx.snd'.prod (const (!b)))
  have test := bool_and' (size.comp row) (bool_and' takes (bool_not.comp rejects))
  exact anyWithInput (fst encCNF encNat) test

theorem splitCandidates_poly : ComputableInPolyTime splitCandidates encCNF (encList encNat) :=
  filterWithInput (CNF.computableInPolyTime_distinctVars encNat)
    (bool_and' (binarySign_poly false) (binarySign_poly true))

set_option maxHeartbeats 700000 in
theorem scanOne_poly : ComputableInPolyTime scanOne encCNF encBool := by
  have both : ComputableInPolyTime
      (fun p : CNF Nat × Nat =>
        Probe.scan 0 (p.1.restrict p.2 false) && Probe.scan 0 (p.1.restrict p.2 true))
      encCursor encBool :=
    bool_and' ((Probe.scan_poly 0).comp (Probe.restrictAt_poly false))
      ((Probe.scan_poly 0).comp (Probe.restrictAt_poly true))
  have tried := anyWithInput (test := fun (g : CNF Nat) v =>
    Probe.scan 0 (g.restrict v false) && Probe.scan 0 (g.restrict v true)) splitCandidates_poly both
  exact ((Probe.emptyRow_poly.ite (const true) tried).comp Probe.unit_poly).of_enc_eq
    (fun f => by cases empty : Probe.emptyRow f.unitPropagate <;> simp [scanOne,empty])

def detectsOne (f : CNF Nat) (e : Edge) : Bool :=
  scanOne (badPhase f e false) && scanOne (badPhase f e true)

theorem detectsOne_eq {f : CNF Nat} (shape : UniqueLits f) (e : Edge) :
    detectsOne f e = detectsAt 1 f e := by
  have valid (s : Bool) : UniqueLits (badPhase f e s) :=
    (shape.restrict _ _).restrict _ _
  simp only [detectsOne,detectsAt,scanOne_eq (valid false),scanOne_eq (valid true)]

theorem detectsOne_poly :
    ComputableInPolyTime (fun p : CNF Nat × Edge => detectsOne p.1 p.2) encOffer encBool :=
  bool_and' (scanOne_poly.comp (badPhase_poly false)) (scanOne_poly.comp (badPhase_poly true))

def evidenceOne (f : CNF Nat) : List Edge := (pairs f.distinctVars).filter (detectsOne f)

theorem evidenceOne_sound {f : CNF Nat} {e : Edge} (hit : e ∈ evidenceOne f)
    {a : Nat → Bool} (model : f.eval a = true) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2
  exact detectsAt_sound (depth := 1)
    (Bool.and_eq_true_iff.mpr ⟨scanOne_implies lo,scanOne_implies hi⟩) model

theorem evidenceOne_eq {f : CNF Nat} (shape : UniqueLits f) : evidenceOne f = evidenceAt 1 f := by
  unfold evidenceOne evidenceAt
  exact List.filter_congr (fun e _ => detectsOne_eq shape e)

theorem evidenceOne_poly : ComputableInPolyTime evidenceOne encCNF encEdges :=
  filterWithInput (pairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) detectsOne_poly

theorem evidenceAt_poly (d : Nat) : ComputableInPolyTime (evidenceAt d) encCNF encEdges :=
  filterWithInput (pairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat))
    (bool_and' ((Probe.scan_poly d).comp (badPhase_poly false))
      ((Probe.scan_poly d).comp (badPhase_poly true)))

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.scanOne_poly
#print axioms CanonicalResidual.HornPair.evidenceOne_poly
#print axioms CanonicalResidual.HornPair.evidenceOne_sound
#print axioms CanonicalResidual.HornPair.evidenceAt_poly
