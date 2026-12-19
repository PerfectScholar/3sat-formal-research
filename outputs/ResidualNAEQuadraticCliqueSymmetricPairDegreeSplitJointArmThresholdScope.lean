import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmRawEnergyEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def zeroProjection (p : ThresholdModel×Nat) : ThresholdModel :=
  (clearModel p.1.1 [p.2],p.1.2)

theorem zero_projection_exact (p : ThresholdModel) (u : Nat) :
    (∃ s : Nat→Int,Ternary s ∧ energy (zeroProjection (p,u)).1 s<(zeroProjection (p,u)).2)↔
      ∃ s : Nat→Int,Ternary s ∧ s u=0 ∧ energy p.1 s<p.2 := by
  constructor
  · rintro ⟨s,valid,paid⟩
    refine ⟨clearSpin [u] s,clear_spin_ternary _ valid,by simp [clearSpin],?_⟩
    change energy (clearModel p.1 [u]) s<p.2 at paid
    rwa [clear_model_energy] at paid
  · rintro ⟨s,valid,zero,paid⟩
    refine ⟨s,valid,?_⟩
    have eq : clearSpin [u] s=s := by
      funext i
      by_cases h : i=u
      · subst i
        simp [clearSpin,zero]
      · simp [clearSpin,h]
    change energy (clearModel p.1 [u]) s<p.2
    rwa [clear_model_energy,eq]

theorem zero_projection_refutation_forces {p : ThresholdModel} {u : Nat}
    (hit : rawModelDecide (zeroProjection (p,u))=some false) {s : Nat→Int} (valid : Ternary s)
    (paid : energy p.1 s<p.2) : s u≠0 := by
  intro zero
  have exact := raw_model_decide_exact hit
  exact Bool.false_ne_true (exact.mpr ((zero_projection_exact p u).mpr ⟨s,valid,zero,paid⟩))

def thresholdScopeSeed (p : ThresholdModel) : List Nat :=
  (modelNames p.1).filter fun u=>rawModelDecide (zeroProjection (p,u))==some false

theorem threshold_seed_support (p : ThresholdModel) :
    (thresholdScopeSeed p).Nodup ∧ thresholdScopeSeed p⊆modelNames p.1 :=
  ⟨(List.nodup_dedup _).filter _,fun _ mem=>(List.mem_filter.mp mem).1⟩

theorem threshold_seed_forced (p : ThresholdModel) {s : Nat→Int} (valid : Ternary s)
    (paid : energy p.1 s<p.2) : signScopeHolds (thresholdScopeSeed p) s := by
  intro u um
  have hit : rawModelDecide (zeroProjection (p,u))=some false := beq_iff_eq.mp (List.mem_filter.mp um).2
  exact zero_projection_refutation_forces hit valid paid

theorem threshold_seed_feasible (p : ThresholdModel) :
    scopedFeasible p (thresholdScopeSeed p)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 := by
  constructor
  · rintro ⟨s,v,_,paid⟩
    exact ⟨s,v,paid⟩
  · rintro ⟨s,v,paid⟩
    exact ⟨s,v,threshold_seed_forced p v paid,paid⟩

def thresholdScope (p : ThresholdModel) : List Nat :=
  (scopeAdvance p.1)^[ (modelNames p.1).length ] (thresholdScopeSeed p)

theorem threshold_scope_feasible (p : ThresholdModel) :
    scopedFeasible p (thresholdScope p)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 :=
  (scope_iterate_feasible p _ _).trans (threshold_seed_feasible p)

theorem threshold_scope_terminal (p : ThresholdModel) : scopeFind p.1 (thresholdScope p)=none :=
  scope_iterate_terminal p.1 _ _ (threshold_seed_support p).1 (threshold_seed_support p).2 (by omega)

def thresholdScopeComplete (p : ThresholdModel) : Bool :=
  (modelNames p.1).all (fun u=>(thresholdScope p).contains u)

theorem threshold_scope_complete_exact (p : ThresholdModel) :
    thresholdScopeComplete p=true↔modelNames p.1⊆thresholdScope p := by
  simp [thresholdScopeComplete,List.all_eq_true,List.subset_def]

def thresholdScopeEnergy (p : ThresholdModel) : Energy :=
  let ns := thresholdScope p
  if thresholdScopeComplete p then signDomainEnergy p else mixedEnergy ns p

theorem threshold_scope_energy_exact (p : ThresholdModel) :
    Iteration.Feasible (thresholdScopeEnergy p)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 := by
  by_cases complete : thresholdScopeComplete p=true
  · rw [thresholdScopeEnergy,ite_eq_left complete,← sign_witness_energy_exact]
    exact (scoped_sign_witness ((threshold_scope_complete_exact p).mp complete)).symm.trans (threshold_scope_feasible p)
  · rw [thresholdScopeEnergy,ite_eq_right complete,mixed_energy_exact,threshold_scope_feasible]

def seededModelDecide (p : ThresholdModel) : Option Bool :=
  (rawModelDecide p).orElse fun _=>rawBooleanDecide (thresholdScopeEnergy (signPairNormalize p))

theorem seeded_model_decide_exact {p : ThresholdModel} {b : Bool} (hit : seededModelDecide p=some b) :
    b=true↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 := by
  cases h : rawModelDecide p with
  | some a => exact raw_model_decide_exact (show rawModelDecide p=some b from by simpa [seededModelDecide,h] using hit)
  | none =>
    have out : rawBooleanDecide (thresholdScopeEnergy (signPairNormalize p))=some b :=
      by simpa [seededModelDecide,h] using hit
    exact (raw_boolean_decide_exact out).trans ((threshold_scope_energy_exact _).trans (sign_pair_normalize_exact p).symm)

theorem seeded_model_preserves_raw {p : ThresholdModel} {b : Bool} (hit : rawModelDecide p=some b) :
    seededModelDecide p=some b := by simp [seededModelDecide,hit]

#print axioms zero_projection_exact
#print axioms zero_projection_refutation_forces
#print axioms threshold_seed_feasible
#print axioms threshold_scope_feasible
#print axioms threshold_scope_terminal
#print axioms threshold_scope_energy_exact
#print axioms seeded_model_decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
