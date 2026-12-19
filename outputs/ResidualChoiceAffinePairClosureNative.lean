import ResidualChoiceAffinePairClosure
import ResidualChoiceAffinePhaseClosureNative
import ResidualSemanticSupportBinaryQuotientNative

namespace CanonicalResidual.ProjectionWidth.AffinePairClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffinePhaseClosure (Lit)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor
  (rejectThreeSAT rejectThreeSAT_sound rejectThreeSAT_poly)

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev X := encPair C R
private abbrev A := encPair X L

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem inspect_poly : ComputableInPolyTime (fun p : Context × Lit => inspect p.1 p.2) A C := by
  let original := fst X L
  let first := snd X L
  let child := TwoTerminal.restrict_poly.comp (original.fst'.prod first)
  let package := (child.prod original.snd').prod first
  let p := fst A L
  let next := snd A L
  have earlier := binary_lt' p.snd'.fst' next.fst'
  have failure := AffinePhaseClosure.failed_poly.comp (p.fst'.fst'.prod next)
  have keep : ComputableInPolyTime (fun q : (Context × Lit) × Lit =>
      decide (q.1.2.1 < q.2.1) && AffinePhaseClosure.failed q.1.1.1 q.2) (encPair A L) encBool :=
    (earlier.ite failure (const false)).of_enc_eq (fun q => by
      apply congrArg encBool
      simp only [Function.comp_apply]
      by_cases order : q.1.2.1 < q.2.1 <;> simp [order])
  have accepted := filterWithInput
    (test := fun (q : Context × Lit) (m : Lit) =>
      decide (q.2.1 < m.1) && AffinePhaseClosure.failed q.1.1 m) original.snd' keep
  let after := encPair A R
  let row := snd after L
  have deny := cons' (flip_poly.comp (fst after L).fst'.snd')
    (cons' (flip_poly.comp row) (const (encOut := R) []))
  have mapDenials := mapWithInput (f := fun (q : (Context × Lit) × List Lit) l => denial q.1.2 l)
    (snd A R) deny
  have machine := mapDenials.comp (id'.prod accepted)
  exact (machine.comp package).of_enc_eq (fun _ => rfl)

theorem learned_poly : ComputableInPolyTime learned C C := by
  let computed := (id' (encIn := C)).prod BinaryAffine.boundary_poly
  have run := flatMapWithInput (f := inspect) (snd C R) inspect_poly
  exact (run.comp computed).of_enc_eq (fun _ => rfl)

theorem strengthen_poly : ComputableInPolyTime strengthen C C :=
  listAppend' id' learned_poly

theorem contract_poly : ComputableInPolyTime contract C C :=
  SemanticSupport.BinaryQuotient.prepare_poly.comp strengthen_poly

theorem binaryReject_poly : ComputableInPolyTime binaryReject C encBool :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp BinaryAffine.binaryCore_poly)

theorem finish_poly : ComputableInPolyTime finish C encBool :=
  binaryReject_poly.ite (const true)
    (AffinePhaseClosure.reject_poly.comp SemanticSupport.BinaryQuotient.prepare_poly)

theorem reject_poly : ComputableInPolyTime reject C encBool :=
  (AffinePhaseClosure.refutes_poly.ite (const true) (finish_poly.comp strengthen_poly)).comp
    AffinePhaseClosure.close_poly

def rejectBeforeCover (f : CNF Nat) : Bool :=
  if reject f then true else rejectThreeSAT f

theorem rejectBeforeCover_sound {f : CNF Nat} (no : rejectBeforeCover f = true) :
    f ∉ ThreeSAT := by
  unfold rejectBeforeCover at no
  split at no
  · exact fun yes => reject_sound (by assumption) yes.2
  · exact rejectThreeSAT_sound no

theorem rejectBeforeCover_retains {f : CNF Nat}
    (no : AffinePhaseClosure.rejectBeforeCover f = true) : rejectBeforeCover f = true := by
  by_cases unary : AffinePhaseClosure.reject f = true
  · simp [rejectBeforeCover,retains_unary unary]
  · have prior : rejectThreeSAT f = true := by
      simpa [AffinePhaseClosure.rejectBeforeCover,unary] using no
    simp [rejectBeforeCover,prior]

theorem rejectBeforeCover_poly : ComputableInPolyTime rejectBeforeCover C encBool :=
  reject_poly.ite (const true) rejectThreeSAT_poly

end CanonicalResidual.ProjectionWidth.AffinePairClosure
