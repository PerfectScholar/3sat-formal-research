import ResidualProjectionWidthCertificate
import ResidualConsequenceClosureNative

namespace CanonicalResidual.ProjectionWidth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input)
open TernaryTable (Sample assignment)

abbrev encInput := encPair encCNF encNat
private abbrev encSample := encList encNat
private abbrev encSamples := encList encSample
abbrev encCertificate := encPair encSample encSamples
abbrev encCheck := encPair encInput encCertificate

theorem visible_poly : ComputableInPolyTime visible encInput encSample :=
  filterWithInput ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNat))
    (bool_not.comp (beq (snd (encPair encCNF encNat) encNat) (fst (encPair encCNF encNat) encNat).snd'))

private theorem side_poly (b : Bool) :
    ComputableInPolyTime (fun q : Input × Sample => (q.1.1.restrict q.1.2 b).eval (assignment q.2))
      (encPair encInput encSample) encBool := by
  let enc := encPair encInput encSample
  let box := fst enc encNat
  let v := snd enc encNat
  have overwrite : ComputableInPolyTime
      (fun z : (Input × Sample) × Nat => Function.update (assignment z.1.2) z.1.1.2 b z.2)
      (encPair enc encNat) encBool := by
    refine (ite_decide (decide_eq' v box.fst'.snd') (const b) (contains box.snd' v)).of_enc_eq ?_
    intro z
    by_cases same : z.2 = z.1.1.2 <;> simp [same, assignment]
  have compiled : ComputableInPolyTime
      (fun q : Input × Sample => q.1.1.eval (Function.update (assignment q.2) q.1.2 b))
      enc encBool := CNF.computableInPolyTime_eval (fst encInput encSample).fst' overwrite
  exact compiled.of_enc_eq (fun q => by rw [CNF.eval_restrict])

theorem projects_poly : ComputableInPolyTime (fun q : Input × Sample => projects q.1 (assignment q.2))
    (encPair encInput encSample) encBool :=
  bool_or' (side_poly false) (side_poly true)

private theorem agreement_poly :
    ComputableInPolyTime (fun p : (Sample × Sample) × List Nat => checkAgreement p.1.1 p.1.2 p.2)
      (encPair (encPair encSample encSample) encSample) encBool := by
  let pair := encPair encSample encSample
  let enc := encPair pair encSample
  have left := (fst enc encNat).fst'.fst'
  have right := (fst enc encNat).fst'.snd'
  have name := snd enc encNat
  exact allWithInput (snd pair encSample) (beq (contains left name) (contains right name))

private theorem coverage_poly :
    ComputableInPolyTime (fun p : Certificate × List Nat =>
      (ConsequenceClosure.shortWords p.2 3).all fun xs => p.1.2.any fun s => checkAgreement p.1.1 s xs)
      (encPair encCertificate encSample) encBool := by
  let enc := encPair encCertificate encSample
  let word := encPair enc encSample
  let ctx := fst word encSample
  let s := snd word encSample
  have test : ComputableInPolyTime (fun w : (Certificate × List Nat) × List Nat =>
      w.1.1.2.any fun s => checkAgreement w.1.1.1 s w.2) word encBool :=
    anyWithInput (fst enc encSample).fst'.snd' (agreement_poly.comp ((ctx.fst'.fst'.fst'.prod s).prod ctx.snd'))
  exact allWithInput ((ConsequenceClosure.shortWords_poly encNat 3).comp (snd encCertificate encSample)) test

set_option maxHeartbeats 800000 in
theorem check_poly : ComputableInPolyTime check encCheck encBool := by
  let ctx := fst encCheck encSample
  let inp := fst encInput encCertificate
  let cert := snd encInput encCertificate
  have valid := projects_poly.comp (ctx.fst'.prod (snd encCheck encSample))
  have models : ComputableInPolyTime (fun q : Input × Certificate =>
      q.2.2.filter (fun s => projects q.1 (assignment s))) encCheck encSamples :=
    filterWithInput cert.snd' valid
  have bad := bool_not.comp (projects_poly.comp (inp.prod cert.fst'))
  have covered := coverage_poly.comp ((cert.fst'.prod models).prod (visible_poly.comp inp))
  exact (bool_and' bad covered).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth

#print axioms CanonicalResidual.ProjectionWidth.check_poly
