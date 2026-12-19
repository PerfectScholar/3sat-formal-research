import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignDomain
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJointIterationNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ds := encList (encPair N I)
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev H := encPair M I

def nonpositiveDiagCheck (m : Model) : Bool := (modelNames m).all (fun u=>decide (localDiag m u≤0))

theorem nonpositive_diag_check_exact (m : Model) :
    nonpositiveDiagCheck m=true↔∀ u∈modelNames m,localDiag m u≤0 := by
  simp [nonpositiveDiagCheck,List.all_eq_true]

theorem nonpositive_diag_check_poly : ComputableInPolyTime nonpositiveDiagCheck M B :=
  allWithInput (test:=fun (m : Model) (u : Nat)=>decide (localDiag m u≤0)) model_names_poly
    (intBin_le' local_diag_poly (const 0))

theorem sign_domain_energy_poly : ComputableInPolyTime signDomainEnergy H encEnergy := by
  let m := fst M I
  let unarySum := intBin_sum.comp ((map (snd N I)).comp m.fst')
  let target := intBin_sub' (intBin_sub' (snd M I) unarySum) (const 1)
  exact target.prod m.snd'

#print axioms nonpositive_diag_check_exact
#print axioms nonpositive_diag_check_poly
#print axioms sign_domain_energy_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
