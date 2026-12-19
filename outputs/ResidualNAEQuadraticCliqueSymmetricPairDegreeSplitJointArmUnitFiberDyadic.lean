import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberBounded
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredWidth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def unitDyadicVectors (n : Nat) : List JointPoint := (dyadicValues n).map fun w=>(0,w)

theorem unit_dyadic_step (k : Int) (positive : 0<k) :
    unitFiberUpdate [0] (0,k) [(0,[(1-k,k)])]=[(0,[(1-2*k,2*k)])] := by
  unfold unitFiberUpdate unitFiberTable
  simp only [List.map_cons,List.map_nil,zero_add,sub_zero]
  have lookup : unitFiberLookup [(0,[(1-k,k)])] 0=[(1-k,k)] := rfl
  rw [lookup]
  simp only [shiftFieldIntervals,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  change [(0,normalizeFieldIntervals [(1-k,k),(1-k+k,k+k),(1-k+(-k),k+(-k))])]=_
  rw [show 1-k+k=1 by ring,show k+(-k)=0 by ring]
  change [(0,insertFieldInterval (1-k,k) (insertFieldInterval (1,k+k) [(1-k+(-k),0)]))]=_
  have h₁ : insertFieldInterval (1,k+k) [(1-k+(-k),0)]=[(1-k+(-k),0),(1,k+k)] := by
    simp [insertFieldInterval,show ¬k+k<1-k+(-k) by omega]
  rw [h₁]
  have h₂ : insertFieldInterval (1-k,k) [(1-k+(-k),0),(1,k+k)]=[(1-2*k,2*k)] := by
    unfold insertFieldInterval
    rw [ite_eq_right (by change ¬k<1-k+(-k); omega),ite_eq_right (by change ¬(0:Int)<1-k; omega)]
    have hull : intervalHull (1-k,k) (1-k+(-k),0)=(1-k+(-k),k) := by
      simp [intervalHull,min_eq_right (by omega : 1-k+(-k)≤1-k),max_eq_left (by omega : (0:Int)≤k)]
    rw [hull]
    unfold insertFieldInterval
    rw [ite_eq_right (by change ¬k<1; omega),ite_eq_right (by change ¬k+k<1-k+(-k); omega)]
    unfold insertFieldInterval
    simp [intervalHull,min_eq_left (by omega : 1-k+(-k)≤1),max_eq_right (by omega : k≤k+k)]
    constructor <;> ring
  rw [h₂]
theorem unit_fiber_dyadic (n : Nat) :
    unitFiberRun [0] (unitDyadicVectors n)=[(0,[(1-((2^n:Nat):Int),((2^n:Nat):Int))])] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change unitFiberUpdate [0] (0,((2^n:Nat):Int)) (unitFiberRun [0] (unitDyadicVectors n))=_
    rw [ih,unit_dyadic_step _ (by positivity)]
    push_cast
    rw [pow_succ,mul_comm ((2: Int)^n) 2]

theorem unit_dyadic_prefix_bound (n : Nat) : UnitFiberPrefixBound 1 [0] (unitDyadicVectors n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change (∀ row∈unitFiberRun [0] (unitDyadicVectors (n+1)),row.2.length≤1) ∧
      UnitFiberPrefixBound 1 [0] (unitDyadicVectors n)
    rw [unit_fiber_dyadic]
    exact ⟨by simp,ih⟩

theorem unit_dyadic_exponential_control (n : Nat) :
    2^n≤(fieldValues (dyadicValues n)).length ∧
    boundedUnitFiberRun (((1,[0]),jointRadius (unitDyadicVectors n)+1),unitDyadicVectors n)=
      some [(0,[(1-((2^n:Nat):Int),((2^n:Nat):Int))])] := by
  refine ⟨dyadic_field_width n,?_⟩
  rw [← unit_fiber_dyadic]
  apply bounded_unit_fiber_complete _ le_rfl (unit_dyadic_prefix_bound n)
  intro q h
  have keys : (unitDyadicVectors n).map Prod.fst=(dyadicValues n).map (fun _=>0) := by
    simp [unitDyadicVectors,List.map_map,Function.comp_def]
  rw [keys] at h
  have h0 : fieldLimit ((dyadicValues n).map (fun _=>0))=0 := by
    unfold fieldLimit
    simp
  have bound := values_bound _ h
  rw [h0] at bound
  simp [show q=0 by omega]

#print axioms unit_fiber_dyadic
#print axioms unit_dyadic_exponential_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


