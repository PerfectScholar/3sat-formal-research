import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThresholdScopeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

theorem scoped_zero_projection_exact (p : ThresholdModel) (ns : List Nat) (u : Nat) (away : u∉ns) :
    scopedFeasible (zeroProjection (p,u)) ns↔
      ∃ s : Nat→Int,Ternary s ∧ signScopeHolds ns s ∧ s u=0 ∧ energy p.1 s<p.2 := by
  constructor
  · rintro ⟨s,v,scope,paid⟩
    refine ⟨clearSpin [u] s,clear_spin_ternary _ v,?_,by simp [clearSpin],?_⟩
    · intro x xm
      have ne : x≠u := fun eq=>away (eq ▸ xm)
      simpa [clearSpin,ne] using scope x xm
    · change energy (clearModel p.1 [u]) s<p.2 at paid
      rwa [clear_model_energy] at paid
  · rintro ⟨s,v,scope,zero,paid⟩
    refine ⟨s,v,scope,?_⟩
    have eq : clearSpin [u] s=s := by
      funext x
      by_cases same : x=u
      · subst x; simp [clearSpin,zero]
      · simp [clearSpin,same]
    change energy (clearModel p.1 [u]) s<p.2
    rwa [clear_model_energy,eq]

def scopeFeedbackCandidate (p : ThresholdModel) (ns : List Nat) (u : Nat) : Bool :=
  !ns.contains u && (scopeCandidate p.1 ns u ||
    rawBooleanDecide (mixedEnergy ns (zeroProjection (p,u)))==some false)

theorem scope_feedback_away {p : ThresholdModel} {ns : List Nat} {u : Nat}
    (hit : scopeFeedbackCandidate p ns u=true) : u∉ns := by
  simp [scopeFeedbackCandidate] at hit
  exact hit.1

theorem scope_feedback_candidate_exact {p : ThresholdModel} {ns : List Nat} {u : Nat}
    (hit : scopeFeedbackCandidate p ns u=true) :
    scopedFeasible p (u::ns)↔scopedFeasible p ns := by
  have away := scope_feedback_away hit
  simp only [scopeFeedbackCandidate,Bool.and_eq_true,Bool.or_eq_true] at hit
  rcases hit.2 with safe | projected
  · exact scope_candidate_preserves p ns u safe
  · have reply : rawBooleanDecide (mixedEnergy ns (zeroProjection (p,u)))=some false :=
      beq_iff_eq.mp projected
    have no : ¬scopedFeasible (zeroProjection (p,u)) ns := by
      intro feasible
      exact Bool.false_ne_true ((raw_boolean_decide_exact reply).mpr ((mixed_energy_exact _ _).mpr feasible))
    constructor
    · rintro ⟨s,v,scope,paid⟩
      exact ⟨s,v,fun x xm=>scope x (List.mem_cons_of_mem _ xm),paid⟩
    · rintro ⟨s,v,scope,paid⟩
      have nz : s u≠0 := fun z=>no ((scoped_zero_projection_exact p ns u away).mpr ⟨s,v,scope,z,paid⟩)
      refine ⟨s,v,?_,paid⟩
      intro x xm
      rcases List.mem_cons.mp xm with rfl|xm
      · exact nz
      · exact scope x xm

def scopeFeedbackFind (p : ThresholdModel) (ns : List Nat) : Option Nat :=
  (modelNames p.1).find? (scopeFeedbackCandidate p ns)

def scopeFeedbackAdvance (p : ThresholdModel) (ns : List Nat) : List Nat :=
  (scopeFeedbackFind p ns).elim ns (·::ns)

def scopeFeedback (p : ThresholdModel) : List Nat :=
  (scopeFeedbackAdvance p)^[ (modelNames p.1).length ] (thresholdScope p)

private theorem scope_feedback_find_some {p : ThresholdModel} {ns : List Nat} {u : Nat}
    (hit : scopeFeedbackFind p ns=some u) :
    u∈modelNames p.1 ∧ scopeFeedbackCandidate p ns u=true :=
  ⟨List.mem_of_find?_eq_some hit,List.find?_some (p:=scopeFeedbackCandidate p ns) hit⟩

theorem scope_feedback_advance_feasible (p : ThresholdModel) (ns : List Nat) :
    scopedFeasible p (scopeFeedbackAdvance p ns)↔scopedFeasible p ns := by
  cases h : scopeFeedbackFind p ns with
  | none => simp [scopeFeedbackAdvance,h]
  | some u => simpa [scopeFeedbackAdvance,h] using scope_feedback_candidate_exact (scope_feedback_find_some h).2

theorem scope_feedback_advance_support (p : ThresholdModel) {ns : List Nat} (nd : ns.Nodup)
    (sub : ns⊆modelNames p.1) :
    (scopeFeedbackAdvance p ns).Nodup ∧ scopeFeedbackAdvance p ns⊆modelNames p.1 := by
  cases h : scopeFeedbackFind p ns with
  | none => exact ⟨by simpa [scopeFeedbackAdvance,h] using nd,by simpa [scopeFeedbackAdvance,h] using sub⟩
  | some u =>
    obtain ⟨um,pass⟩ := scope_feedback_find_some h
    rw [scopeFeedbackAdvance,h]
    refine ⟨List.nodup_cons.mpr ⟨scope_feedback_away pass,nd⟩,?_⟩
    intro x xm
    rcases List.mem_cons.mp xm with rfl|xm
    · exact um
    · exact sub xm

theorem scope_feedback_iterate (p : ThresholdModel) (ns : List Nat) (k : Nat)
    (nd : ns.Nodup) (sub : ns⊆modelNames p.1) :
    ((scopeFeedbackAdvance p)^[k] ns).Nodup ∧
      (scopeFeedbackAdvance p)^[k] ns⊆modelNames p.1 ∧
      (scopedFeasible p ((scopeFeedbackAdvance p)^[k] ns)↔scopedFeasible p ns) := by
  induction k with
  | zero => exact ⟨nd,sub,Iff.rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have good := scope_feedback_advance_support p ih.1 ih.2.1
    exact ⟨good.1,good.2,(scope_feedback_advance_feasible p _).trans ih.2.2⟩

theorem threshold_scope_support (p : ThresholdModel) :
    (thresholdScope p).Nodup ∧ thresholdScope p⊆modelNames p.1 :=
  scope_iterate_support p.1 _ _ (threshold_seed_support p).1 (threshold_seed_support p).2

theorem scope_feedback_feasible (p : ThresholdModel) :
    scopedFeasible p (scopeFeedback p)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 :=
  (scope_feedback_iterate p _ _ (threshold_scope_support p).1 (threshold_scope_support p).2).2.2.trans
    (threshold_scope_feasible p)

theorem scope_feedback_iterate_terminal (p : ThresholdModel) (ns : List Nat) (k : Nat)
    (nd : ns.Nodup) (sub : ns⊆modelNames p.1) (fuel : (modelNames p.1).length≤ns.length+k) :
    scopeFeedbackFind p ((scopeFeedbackAdvance p)^[k] ns)=none := by
  induction k generalizing ns with
  | zero =>
    cases h : scopeFeedbackFind p ns with
    | none => exact h
    | some u =>
      have good := scope_feedback_advance_support p nd sub
      have len := good.1.length_le_of_subset good.2
      rw [scopeFeedbackAdvance,h] at len
      simp at len
      omega
  | succ k ih =>
    cases h : scopeFeedbackFind p ns with
    | none =>
      have fixed : scopeFeedbackAdvance p ns=ns := by simp [scopeFeedbackAdvance,h]
      rw [Function.iterate_fixed fixed,h]
    | some u =>
      have good := scope_feedback_advance_support p nd sub
      rw [Function.iterate_succ_apply]
      apply ih _ good.1 good.2
      rw [scopeFeedbackAdvance,h]
      simp
      omega

theorem scope_feedback_terminal (p : ThresholdModel) : scopeFeedbackFind p (scopeFeedback p)=none :=
  scope_feedback_iterate_terminal p _ _ (threshold_scope_support p).1 (threshold_scope_support p).2 (by omega)

def feedbackEnergy (p : ThresholdModel) : Energy := mixedEnergy (scopeFeedback p) p

theorem feedback_energy_exact (p : ThresholdModel) :
    Iteration.Feasible (feedbackEnergy p)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 :=
  (mixed_energy_exact _ _).trans (scope_feedback_feasible p)

#print axioms scoped_zero_projection_exact
#print axioms scope_feedback_candidate_exact
#print axioms scope_feedback_feasible
#print axioms scope_feedback_terminal
#print axioms feedback_energy_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
