import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateProjectedBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000

def cliqueMinorityCount (p : CliqueProjection) (a : Nat→Bool) : Nat :=
  min (p.1.countP a) (p.1.length-p.1.countP a)

def cliqueResidualDeviation (p : CliqueProjection) (a : Nat→Bool) : Nat :=
  max (cliqueProjectedSize p%2) (p.1.length-p.2.1-2*cliqueMinorityCount p a)

def cliqueProjectionFloorScore (p : CliqueProjection) : Int :=
  p.2.2*(((cliqueProjectedSize p%2:Nat):Int)-(cliqueProjectedSize p:Int))

theorem clique_clamp_deviation_closed (s h k : Nat) (bound : k ≤ s) :
    (cliqueCountDeviation (s+h) (cliqueClampCount (s+h) k (k+h)))^2=
      ((max ((s+h)%2) (s-h-2*min k (s-k)):Nat):Int)^2 := by
  let d := cliqueCountDeviation (s+h) (cliqueClampCount (s+h) k (k+h))
  let r := max ((s+h)%2) (s-h-2*min k (s-k))
  have sign : d=(r:Int)∨d= -(r:Int) := by
    unfold d r cliqueCountDeviation cliqueClampCount
    omega
  change d^2=(r:Int)^2
  rcases sign with eq|eq
  · rw [eq]
  · rw [eq]
    ring

theorem clique_projected_score_minority (p : CliqueProjection) (a : Nat→Bool) :
    cliqueProjectedScore p a =
      p.2.2*((cliqueResidualDeviation p a:Int)^2-(cliqueProjectedSize p:Int)) := by
  unfold cliqueProjectedScore cliqueCountScore cliqueProjectedCount cliqueResidualDeviation
    cliqueMinorityCount cliqueProjectedSize
  rw [clique_clamp_deviation_closed _ _ _ (List.countP_le_length ..)]

theorem clique_projection_safe_constant (p : CliqueProjection) (safe : p.1.length≤p.2.1+1) (a : Nat→Bool) :
    cliqueProjectedScore p a=cliqueProjectionFloorScore p := by
  have eq : cliqueResidualDeviation p a=cliqueProjectedSize p%2 := by
    unfold cliqueResidualDeviation cliqueProjectedSize cliqueMinorityCount
    omega
  rw [clique_projected_score_minority,eq]
  unfold cliqueProjectionFloorScore
  have parity : cliqueProjectedSize p%2=0∨cliqueProjectedSize p%2=1 := by omega
  rcases parity with h|h <;> simp [h]

abbrev cliqueProjectionMixed (p : CliqueProjection) (a : Nat→Bool) : Prop :=
  0<p.1.countP a ∧ p.1.countP a<p.1.length

theorem clique_projected_gap_two_three (p : CliqueProjection)
    (gap : p.1.length=p.2.1+2∨p.1.length=p.2.1+3) (a : Nat→Bool) :
    cliqueProjectedScore p a =
      cliqueProjectionFloorScore p +
        if cliqueProjectionMixed p a then 0
        else p.2.2*(((p.1.length-p.2.1:Nat):Int)^2-((cliqueProjectedSize p%2:Nat):Int)) := by
  classical
  let n := cliqueProjectedSize p
  let g := p.1.length-p.2.1
  have bound := List.countP_le_length (l:=p.1) (p:=a)
  have parity : n%2=0∨n%2=1 := by omega
  have read : cliqueProjectionFloorScore p=p.2.2*(((n%2:Nat):Int)-(n:Int)) := rfl
  by_cases mixed : cliqueProjectionMixed p a
  · have m : 1≤cliqueMinorityCount p a := by
      unfold cliqueProjectionMixed at mixed
      unfold cliqueMinorityCount
      omega
    have deviation : cliqueResidualDeviation p a=n%2 := by
      unfold cliqueResidualDeviation
      change max (n%2) (g-2*cliqueMinorityCount p a)=n%2
      rcases gap with h|h <;> dsimp [g,n,cliqueProjectedSize] at * <;> omega
    rw [clique_projected_score_minority,deviation,ite_eq_left mixed,add_zero,read]
    change p.2.2*(((n%2:Nat):Int)^2-(n:Int))=p.2.2*(((n%2:Nat):Int)-(n:Int))
    rcases parity with h|h <;> simp [h]
  · have m : cliqueMinorityCount p a=0 := by
      unfold cliqueProjectionMixed at mixed
      unfold cliqueMinorityCount
      omega
    have deviation : cliqueResidualDeviation p a=g := by
      unfold cliqueResidualDeviation
      change max (n%2) (g-2*cliqueMinorityCount p a)=g
      rw [m]
      dsimp [g,n,cliqueProjectedSize]
      omega
    rw [clique_projected_score_minority,deviation,ite_eq_right mixed,read]
    change p.2.2*((g:Int)^2-(n:Int))=
      p.2.2*(((n%2:Nat):Int)-(n:Int))+
        p.2.2*((g:Int)^2-((n%2:Nat):Int))
    ring

#print axioms clique_clamp_deviation_closed
#print axioms clique_projected_score_minority
#print axioms clique_projection_safe_constant
#print axioms clique_projected_gap_two_three

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

