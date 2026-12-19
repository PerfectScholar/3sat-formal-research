import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCostTableScale
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairTwoPortLower

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

def symmetricPacket (w : Nat) : HubLeaf := (2*w,2*w,2*w)

def symmetricHubInput (xs : List Nat) : HubInput := ((xs.sum+1,xs.sum+1),xs.map symmetricPacket)

theorem symmetric_hub_packets_exact (xs : List Nat) :
    weightedHub (symmetricHubInput xs) = hubNetwork xs := by
  simp only [weightedHub,symmetricHubInput,hubNetwork,hubDemand,List.zipIdx_map,List.map_map,Function.comp_def]
  congr 1
  rw [List.flatMap_map]
  rfl

private theorem double_power_gcd (n : Nat) :
    demandGcd ((powerLoads (n+1)).map symmetricPacket) = 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.gcd (2*2^(n+1)) (demandGcd ((powerLoads (n+1)).map symmetricPacket)) = 2
    rw [ih,Nat.gcd_eq_right (dvd_mul_right 2 (2^(n+1)))]

theorem power_hub_scaled_demand (n : Nat) :
    scaledHubDemand (symmetricHubInput (powerLoads n)) = 2^n-1 := by
  cases n with
  | zero => rfl
  | succ n =>
    have scale : demandScale ((powerLoads (n+1)).map symmetricPacket) = 2 := by
      rw [demandScale,double_power_gcd]
      rfl
    simp only [scaledHubDemand,symmetricHubInput,scale,demandLimit,divideDemand,List.map_map,Function.comp_def,
      symmetricPacket,Nat.mul_comm 2,Nat.mul_div_cancel _ (by decide : 0 < 2),List.map_id',power_loads_sum]

private theorem power_load_length (n : Nat) : (powerLoads n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powerLoads,ih]

theorem power_hub_linear_budget_declines (n perLeaf : Nat) :
    tryLinearScaledHub perLeaf (symmetricHubInput (powerLoads n)) = none ↔ n*perLeaf < 2^n-1 := by
  rw [tryLinearScaledHub,try_scaled_hub_none,power_hub_scaled_demand]
  simp only [symmetricHubInput,List.length_map,power_load_length]

#print axioms symmetric_hub_packets_exact
#print axioms power_hub_scaled_demand
#print axioms power_hub_linear_budget_declines

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
