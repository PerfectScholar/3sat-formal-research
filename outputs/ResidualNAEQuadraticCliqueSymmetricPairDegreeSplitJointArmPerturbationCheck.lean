import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPerturbationPatch
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmGapPrecheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

def perturbCertificate (rs : Ramps) (rows : GridRows) : Bool :=
  let radius := baseRadius (gridFine rows)
  if radius=0 then true
  else if signedProfile rs (radius:Int)=0 then
    monotoneHeadCheck rs (0,(radius:Int)) (gridCoarse rows)==some true
  else false

theorem perturb_certificate_sound {rs : Ramps} {rows : GridRows}
    (unique : (rows.map Prod.fst).Nodup) (passed : perturbCertificate rs rows=true) :
    SampleFits rs (perturbedRows rows)↔SampleFits rs (gridCoarse rows) := by
  let radius := baseRadius (gridFine rows)
  by_cases empty : radius=0
  · rw [perturb_radius_zero_rows empty]
  · by_cases zero : signedProfile rs (radius:Int)=0
    · have hit : monotoneHeadCheck rs (0,(radius:Int)) (gridCoarse rows)=some true := by
        simpa [perturbCertificate,radius,empty,zero,beq_iff_eq] using passed
      have nd : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [(perturb_labels rows).1]
      have head := (monotone_head_check_exact nd hit).mp rfl
      exact perturb_sample_fit_exact unique (Nat.pos_of_ne_zero empty) le_rfl zero head
    · simp [perturbCertificate,radius,empty,zero] at passed

theorem perturb_certificate_complete_proxy {rs : Ramps} {rows : GridRows}
    (unique : (rows.map Prod.fst).Nodup) (zero : signedProfile rs (baseRadius (gridFine rows):Int)=0)
    (head : HeadFits rs (0,(baseRadius (gridFine rows):Int)) (gridCoarse rows)) :
    perturbCertificate rs rows=true := by
  let radius := baseRadius (gridFine rows)
  by_cases empty : radius=0
  · simp [perturbCertificate,radius,empty]
  · have nd : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [(perturb_labels rows).1]
    have hit := (monotone_head_zero_pass nd zero).mpr head
    simp [perturbCertificate,radius,empty,zero,hit]

def perturbSampleCheck (rs : Ramps) (rows : GridRows) : Option Bool :=
  if perturbCertificate rs rows then gapPrecheckedSample rs (gridCoarse rows) else none

theorem perturb_sample_check_exact {rs : Ramps} {rows : GridRows} {o : Bool}
    (unique : (rows.map Prod.fst).Nodup) (hit : perturbSampleCheck rs rows=some o) :
    o=true↔SampleFits rs (perturbedRows rows) := by
  by_cases passed : perturbCertificate rs rows=true
  · have eq : gapPrecheckedSample rs (gridCoarse rows)=some o := by simpa [perturbSampleCheck,passed] using hit
    have nd : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [(perturb_labels rows).1]
    exact (gap_prechecked_sample_exact nd eq).trans (perturb_certificate_sound unique passed).symm
  · simp [perturbSampleCheck,passed] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev E := encPair N (encPair I I)
private abbrev Es := encList E
private abbrev R := encList (encPair N N)
private abbrev A := encPair R Es
private abbrev OB := encOption B

theorem perturb_certificate_poly :
    ComputableInPolyTime (fun p : Ramps×GridRows=>perturbCertificate p.1 p.2) A B := by
  let rs := fst R Es
  let rows := snd R Es
  let radius := base_radius_poly.comp (grid_fine_poly.comp rows)
  let r := intBin_natCast.comp radius
  let value := signed_profile_poly.comp (rs.prod r)
  let head := (const (encOut:=N) 0).prod r
  let decision := monotone_head_check_poly.comp ((rs.prod head).prod (grid_coarse_poly.comp rows))
  let yes := beq decision (const (encOut:=OB) (some true))
  exact ((beq radius (const 0)).ite (const true)
    ((beq value (const 0)).ite yes (const false))).of_enc_eq (fun p=>by simp [perturbCertificate])

theorem perturb_sample_check_poly :
    ComputableInPolyTime (fun p : Ramps×GridRows=>perturbSampleCheck p.1 p.2) A OB := by
  let reduced := gap_prechecked_sample_poly.comp ((fst R Es).prod (grid_coarse_poly.comp (snd R Es)))
  exact perturb_certificate_poly.ite reduced (const none)

theorem perturb_sample_controls :
    perturbCertificate (centeredRamps 8 2) [(0,16,1),(1,16,2)]=true ∧
    perturbSampleCheck (centeredRamps 8 2) [(0,16,1),(1,16,2)]=some true ∧
    perturbCertificate [(12,1),(30,1)] [(0,20,1),(1,20,-1)]=true ∧
    perturbSampleCheck [(12,1),(30,1)] [(0,20,1),(1,20,-1)]=some false := by decide

#print axioms perturb_certificate_sound
#print axioms perturb_certificate_complete_proxy
#print axioms perturb_sample_check_exact
#print axioms perturb_certificate_poly
#print axioms perturb_sample_check_poly
#print axioms perturb_sample_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
