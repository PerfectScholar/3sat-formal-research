import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxyModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def dyadicValues : Nat → List Int
  | 0 => []
  | n+1 => (2^n:Nat)::dyadicValues n

theorem dyadic_interval (n k : Nat) (hk : k<2^n) :
    (k:Int) ∈ fieldValues (dyadicValues n) := by
  induction n generalizing k with
  | zero =>
    have z : k=0 := by simp at hk; omega
    simp [z,dyadicValues,fieldValues]
  | succ n ih =>
    by_cases small : k<2^n
    · exact (extend_values_mem (2^n:Nat) (fieldValues (dyadicValues n)) _).mpr
        ⟨(k:Int),ih k small,Or.inl rfl⟩
    · have rest : k-2^n<2^n := by rw [pow_succ] at hk; omega
      refine (extend_values_mem (2^n:Nat) (fieldValues (dyadicValues n)) _).mpr
        ⟨((k-2^n:Nat):Int),ih _ rest,Or.inr (Or.inl ?_)⟩
      rw [Nat.cast_sub (by omega : 2^n≤k)]
      ring

theorem dyadic_field_width (n : Nat) : 2^n ≤ (fieldValues (dyadicValues n)).length := by
  have into : ∀ k ∈ Finset.range (2^n), (k:Int) ∈ (fieldValues (dyadicValues n)).toFinset :=
    fun k hk => List.mem_toFinset.mpr (dyadic_interval n k (Finset.mem_range.mp hk))
  have inj : Set.InjOn (fun k : Nat => (k:Int)) (Finset.range (2^n) : Set Nat) := by
    intro a _ b _ h
    change (a:Int)=(b:Int) at h
    exact_mod_cast h
  have count := Finset.card_le_card_of_injOn (fun k : Nat => (k:Int)) into inj
  rwa [Finset.card_range,List.toFinset_card_of_nodup (values_nodup _)] at count

def descendingBoundary (n : Nat) : Charges :=
  [(1,((2^(n+1):Nat):Int)),(2,((2^(n+1):Nat):Int))]++
    (dyadicValues n).zipIdx.map (fun (w,i) => (100+i,w))

theorem descending_boundary_width (n : Nat) :
    2^n ≤ (fieldValues ((descendingBoundary n).map Prod.snd)).length := by
  have eq : (descendingBoundary n).map Prod.snd =
      ((2^(n+1):Nat):Int)::((2^(n+1):Nat):Int)::dyadicValues n := by
    simp [descendingBoundary,List.map_map,Function.comp_def,List.zipIdx_map_fst]
  rw [eq]
  exact ((dyadic_field_width n).trans (extend_length _ (values_nodup _))).trans (extend_length _ (extend_nodup _ _))

theorem exponential_width_control :
    1024 ≤ (fieldValues ((descendingBoundary 10).map Prod.snd)).length ∧
    (compressedBoundary [(1024,1),(3072,1)] (descendingBoundary 10)).length=3 ∧
    zeroProxyCheck [(1024,1),(3072,1)] 30 (descendingBoundary 10)=true := by
  refine ⟨?_,?_⟩
  · exact descending_boundary_width 10
  · decide

#print axioms dyadic_field_width
#print axioms exponential_width_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

