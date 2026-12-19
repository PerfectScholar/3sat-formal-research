import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitTwoArmObjective

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TwoArmObjective

open OneSidedObjective
open scoped BigOperators

set_option maxHeartbeats 3000000

def activeNeighbors (m : Model) (u : Nat) : List Nat :=
  (incidentNames m u).filter (fun w => coeff m u w != 0)

theorem active_away {m : Model} {u w : Nat} (h : w ∈ activeNeighbors m u) : w ≠ u := by
  have mem := (List.mem_filter.mp h).1
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp mem)
  exact incident_away hd

theorem active_distinct {m : Model} {u v w : Nat} (h : activeNeighbors m u = [v,w]) :
    v ≠ w ∧ v ≠ u ∧ w ≠ u := by
  have nd : (activeNeighbors m u).Nodup := (List.nodup_dedup _).filter _
  rw [h] at nd
  have vm : v ∈ activeNeighbors m u := by simp [h]
  have wm : w ∈ activeNeighbors m u := by simp [h]
  exact ⟨by simpa using nd,active_away vm,active_away wm⟩

theorem active_field (m : Model) (u : Nat) (s : Nat → Int) :
    fieldRows (incidentRows m u) s = spinField (activeNeighbors m u).toFinset (coeff m u) s := by
  rw [incident_field_all]
  unfold spinField
  symm
  apply Finset.sum_subset
  · intro w hw
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
  · intro w hw off
    have zero : coeff m u w = 0 := by
      by_contra nz
      exact off (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hw,bne_iff_ne.mpr nz⟩))
    simp [zero]

theorem two_field {m : Model} {u v w : Nat} (h : activeNeighbors m u = [v,w]) (s : Nat → Int) :
    fieldRows (incidentRows m u) s = coeff m u v*s v+coeff m u w*s w := by
  rw [active_field,h]
  simp [spinField,(active_distinct h).1]

def residual (m : Model) (u : Nat) : Model := contractModel m u u 0

theorem residual_energy (m : Model) (u : Nat) (s : Nat → Int) :
    energy (residual m u) s = energy m (updateSpin s u 0) := by
  simp [residual,contract_energy,signedMove]

theorem residual_invariant (m : Model) (u : Nat) (s : Nat → Int) (x : Int) :
    energy (residual m u) (updateSpin s u x) = energy (residual m u) s := by
  rw [residual_energy,residual_energy]
  congr 1
  funext w
  by_cases he : w=u <;> simp [updateSpin,he]

theorem model_decomposition {m : Model} {u v w : Nat} (h : activeNeighbors m u = [v,w]) (s : Nat → Int) :
    energy m s = energy (residual m u) s +
      centerCost (localDiag m u) (coeff m u v) (coeff m u w) (s u) (s v) (s w) := by
  have d := energy_update_delta m u s 0
  rw [two_field h,← residual_energy] at d
  unfold centerCost
  linarith only [d]

def scaleModel (m : Model) (k : Int) : Model :=
  (m.1.map fun d => (d.1,k*d.2),m.2.map fun w => (w.1,k*w.2))

theorem scale_energy (m : Model) (k : Int) (s : Nat → Int) :
    energy (scaleModel m k) s = k*energy m s := by
  have charge : ∀ ds : Charges, ((ds.map fun d => (d.1,k*d.2)).map (unary s)).sum =
      k*(ds.map (unary s)).sum := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons,List.sum_cons,ih,unary]
      ring
  have bonds : ∀ ws : List Coupling, ((ws.map fun w => (w.1,k*w.2)).map (bond s)).sum =
      k*(ws.map (bond s)).sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons,ih,bond]
      ring
  simp only [energy,scaleModel,charge,bonds,mul_add]

def projectModel (m : Model) (u v w : Nat) : Model :=
  let a := localDiag m u
  let b := coeff m u v
  let c := coeff m u w
  let base := scaleModel (residual m u) 2
  ((v,newDiag a b)::(w,newDiag a c)::base.1,((v,w),newBond a b c)::base.2)

def projectThreshold (m : Model) (u : Nat) (threshold : Int) : Int :=
  2*threshold-newConst (localDiag m u)

theorem projected_model_energy (m : Model) (u v w : Nat)
    (h : Closure (localDiag m u) (coeff m u v) (coeff m u w)) (s : Nat → Int) (valid : Ternary s) :
    energy (projectModel m u v w) s + newConst (localDiag m u) =
      2*(energy (residual m u) s+projected (localDiag m u) (coeff m u v) (coeff m u w) (s v) (s w)) := by
  have rep := closure_representation _ _ _ h (s v) (s w) (valid v) (valid w)
  have sc := scale_energy (residual m u) 2 s
  unfold quad at rep
  simp only [projectModel,energy,List.map_cons,List.sum_cons,unary,bond] at sc ⊢
  linarith only [sc,rep]

theorem projection_feasible {m : Model} {u v w : Nat} (support : activeNeighbors m u = [v,w])
    (closes : Closure (localDiag m u) (coeff m u v) (coeff m u w)) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy m s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy (projectModel m u v w) s < projectThreshold m u threshold := by
  constructor
  · rintro ⟨s,valid,h⟩
    refine ⟨s,valid,?_⟩
    have orig := model_decomposition support s
    have lower := projected_lower (localDiag m u) (coeff m u v) (coeff m u w) (s u) (s v) (s w) (valid u)
    have reduced := projected_model_energy m u v w closes s valid
    unfold projectThreshold
    omega
  · rintro ⟨s,valid,h⟩
    let x := bestSpin (localDiag m u) (coeff m u v) (coeff m u w) (s v) (s w)
    let t := updateSpin s u x
    have tv : t v = s v := by simp [t,updateSpin,(active_distinct support).2.1]
    have tw : t w = s w := by simp [t,updateSpin,(active_distinct support).2.2]
    have tu : t u = x := by simp [t,updateSpin]
    have orig := model_decomposition support t
    rw [tv,tw,tu] at orig
    change energy m t = energy (residual m u) t + _ at orig
    rw [show energy (residual m u) t = energy (residual m u) s from residual_invariant m u s x] at orig
    have exactX := best_spin_exact (localDiag m u) (coeff m u v) (coeff m u w) (s v) (s w)
    change centerCost _ _ _ x _ _ = _ at exactX
    rw [exactX] at orig
    have reduced := projected_model_energy m u v w closes s valid
    refine ⟨t,update_ternary valid (best_spin_value ..),?_⟩
    unfold projectThreshold at h
    omega

#print axioms active_field
#print axioms model_decomposition
#print axioms projected_model_energy
#print axioms projection_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TwoArmObjective

