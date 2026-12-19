import ResidualCNFParityEliminationMatchingSignedQuotient
import ResidualAffineBinaryAbsorptionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport

set_option maxHeartbeats 3900000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encPair encUnary L
private abbrev T := encPair V V
private abbrev A := encPair V L
private abbrev As := encList A
private abbrev D := encPair R encUnary
private abbrev Ds := encList D
private abbrev S := encPair XORSAT.encoding C
private abbrev P := encParityCNF
private abbrev O := encOption C
private abbrev Answer := encOption B

private theorem orient_poly : ComputableInPolyTime (fun p : CNF Nat × ChoiceMatching.Tag =>
    orient p.1 p.2) (encPair C T) A := by
  let input := snd C T
  let a := input.fst'
  let b := input.snd'
  let pol := bool_not.comp (ChoiceMatching.conflict_poly.comp (((fst C T).prod a).prod b))
  exact a.prod (b.snd'.fst'.prod pol)

private theorem signedTags_poly : ComputableInPolyTime (fun p : CNF Nat × List ChoicePair.Choice =>
    signedTags p.1 p.2) (encPair C (encList V)) As := by
  let K := encPair C (encList T)
  let turn := mapWithInput (f := fun (p : CNF Nat × List ChoiceMatching.Tag) t => orient p.1 t)
    (snd C (encList T)) (orient_poly.comp ((fst K T).fst'.prod (snd K T)))
  exact turn.comp ((fst C (encList V)).prod ChoiceMatching.tags_poly)

private theorem checked_poly : ComputableInPolyTime (fun p : CNF Nat × List SignedTag =>
    checked p.1 p.2) (encPair C As) B := by
  let K := encPair C As
  let outer := fst (encPair K A) A
  let a := outer.snd'
  let b := snd (encPair K A) A
  let sameRow := beq a.fst'.fst' b.fst'.fst'
  let edge := ChoiceMatching.conflict_poly.comp ((outer.fst'.fst'.prod a.fst').prod b.fst')
  let clashes := bool_and' (beq a.snd'.fst' b.snd'.fst') (bool_not.comp (beq a.snd'.snd' b.snd'.snd'))
  let inner := allWithInput
    (test := fun (p : (CNF Nat × List SignedTag) × SignedTag) b => checkPair p.1.1 p.2 b)
    (fst K A).snd' (bool_or' sameRow (beq edge clashes))
  exact allWithInput (snd C As) inner

private theorem rowLiterals_poly : ComputableInPolyTime (fun p : List SignedTag × ChoicePair.Domain =>
    rowLiterals p.1 p.2) (encPair As D) R := by
  let K := encPair As D
  let wanted := (fst K A).snd'.snd'
  let actual := (snd K A).fst'.fst'
  let rows := filterWithInput (test := fun (p : List SignedTag × ChoicePair.Domain) t => t.1.1 == p.2.2)
    (fst As D) (beq actual wanted)
  exact (map (snd V L)).comp rows

private theorem quotient_poly : ComputableInPolyTime (fun p : List SignedTag × List ChoicePair.Domain =>
    quotient p.1 p.2) (encPair As Ds) C :=
  mapWithInput (f := fun (p : List SignedTag × List ChoicePair.Domain) d => rowLiterals p.1 d)
    (snd As Ds) (rowLiterals_poly.comp ((fst (encPair As Ds) D).fst'.prod (snd (encPair As Ds) D)))

theorem compile_poly : ComputableInPolyTime compile S O := by
  let rows := (zipIdx R).comp choices_poly
  let table := snd XORSAT.encoding C
  let marked := signedTags_poly.comp (table.prod (ChoicePair.options_poly.comp rows))
  let valid := checked_poly.comp (table.prod marked)
  let output := (optionSome C).comp (quotient_poly.comp (marked.prod rows))
  exact valid.ite output (const none)

theorem reduce_poly : ComputableInPolyTime reduce P O := by
  let contract := optionMapWithInput (f := fun (_ : Board) q => BinaryQuotient.prepare q)
    compile_poly (BinaryQuotient.prepare_poly.comp (snd S C))
  let prepared := ready_poly.ite contract (const (encOut := O) none)
  exact shapeCheck_poly.ite (prepared.comp Fundamental.prepare_poly) (const none)

def probe (f : ParityCNF) : Option Bool :=
  (reduce f).bind CanonicalResidual.AffineBinaryAbsorption.decideCNF

theorem probe_exact {f : ParityCNF} {b : Bool} (hit : probe f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨q,ready,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (CanonicalResidual.AffineBinaryAbsorption.decideCNF_exact answer).trans (reduce_exact ready)

theorem probe_poly : ComputableInPolyTime probe P Answer := by
  let tested := optionElimWithInput
    (body := fun (_ : ParityCNF) q => CanonicalResidual.AffineBinaryAbsorption.decideCNF q)
    reduce_poly (const (encOut := Answer) none) (CanonicalResidual.AffineBinaryAbsorption.decideCNF_poly.comp (snd P C))
  exact tested.of_enc_eq fun f => by cases h : reduce f <;> simp [probe,h]

def runWithSignedQuotient (deficitCap fallbackCap : Nat) (f : ParityCNF) : Option Bool :=
  (probe f).orElse fun _ => runWithDeficit deficitCap fallbackCap f

theorem runWithSignedQuotient_exact {deficitCap fallbackCap : Nat} {f : ParityCNF} {b : Bool}
    (hit : runWithSignedQuotient deficitCap fallbackCap f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  cases step : probe f with
  | none => exact runWithDeficit_exact (by simpa [runWithSignedQuotient,step] using hit)
  | some _ => exact probe_exact (by simpa [runWithSignedQuotient,step] using hit)

theorem runWithSignedQuotient_poly (deficitCap fallbackCap : Nat) :
    ComputableInPolyTime (runWithSignedQuotient deficitCap fallbackCap) P Answer :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly probe_poly (runWithDeficit_poly deficitCap fallbackCap)

theorem runWithSignedQuotient_extends {deficitCap fallbackCap : Nat} {f : ParityCNF} {b : Bool}
    (old : runWithDeficit deficitCap fallbackCap f = some b) :
    runWithSignedQuotient deficitCap fallbackCap f = some b := by
  cases step : probe f with
  | none => simpa [runWithSignedQuotient,step] using old
  | some value =>
    have same : value = b := Bool.eq_iff_iff.mpr ((probe_exact step).trans (runWithDeficit_exact old).symm)
    simp [runWithSignedQuotient,step,same]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
