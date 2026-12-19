import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointExtension
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornControls

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (adjacent adjacent_iff)

set_option maxRecDepth 19000
set_option maxHeartbeats 2600000

/-- A small explicit replay of consequences already present in the solver's Horn formulas. -/
inductive TraceStep where
  | edge (u v : Nat)
  | refl (v : Nat)
  | symm (kind : Bool) (u v : Nat)
  | trans (u v w : Nat)
  | transport (u v w : Nat)
  | star (u v w : Nat)
  | imp (first second : Test)

def TraceStep.premises : TraceStep → List Test
  | .edge .. | .refl .. => []
  | .symm k u v => [(k,(u,v))]
  | .trans u v w => [(false,(u,v)),(false,(v,w))]
  | .transport u v w => [(false,(u,v)),(true,(v,w))]
  | .star u v w => [(true,(u,v)),(true,(v,w))]
  | .imp a _ => [a]

def TraceStep.result : TraceStep → Test
  | .edge u v => (true,(u,v))
  | .refl v => (false,(v,v))
  | .symm k u v => (k,(v,u))
  | .trans u _ w | .star u _ w => (false,(u,w))
  | .transport u _ w => (true,(u,w))
  | .imp _ b => other b

def TraceStep.legal (g : ColourGraph) (probes : List Query) : TraceStep → Bool
  | .edge u v => adjacent g u v
  | .refl v => g.1.contains v
  | .symm _ u v => g.1.contains u && g.1.contains v
  | .trans u v w | .transport u v w =>
    g.1.contains u && (g.1.contains v && g.1.contains w)
  | .star u v w =>
    (g.1.contains u && (g.1.contains v && g.1.contains w)) && hasStar g (u,v,w)
  | .imp a b => probes.contains (a,b)

private theorem trace_step_sound {g : ColourGraph} {probes : List Query} {σ : Nat → Bool}
    (boardModel : (board g).eval σ = true)
    (supported : ∀ q ∈ probes, σ (atomOf q.1) = true → σ (atomOf (other q.2)) = true)
    (s : TraceStep) (legal : s.legal g probes = true)
    (holds : ∀ t ∈ s.premises, σ (atomOf t) = true) : σ (atomOf s.result) = true := by
  cases s with
  | edge u v =>
    have edge : adjacent g u v = true := legal
    rcases adjacent_iff.mp edge with forward | backward
    · exact board_edge_fact boardModel forward
    · have used : ([],some (atom true u v)) ∈ rules g :=
        List.mem_append_right _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨(v,u),backward,by simp [across]⟩))
      exact (board_exact g σ).mp boardModel _ used (by simp)
  | refl v =>
    exact board_refl boardModel (List.contains_iff_mem.mp legal)
  | symm k u v =>
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp legal
    have used : ([atom k u v],some (atom k v u)) ∈ rules g :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨(u,v),mem_pairs.mpr
          ⟨List.mem_dedup.mpr (List.contains_iff_mem.mp hu),List.mem_dedup.mpr (List.contains_iff_mem.mp hv)⟩,
          by cases k <;> simp [symmetric]⟩)))
    have premise : σ (atom k u v) = true := holds _ List.mem_cons_self
    exact (board_exact g σ).mp boardModel _ used (by simpa using premise)
  | trans u v w =>
    obtain ⟨hu,both⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp both
    have used : ([atom false u v,atom false v w],some (atom false u w)) ∈ rules g :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨(u,v,w),mem_triples.mpr
          ⟨List.mem_dedup.mpr (List.contains_iff_mem.mp hu),List.mem_dedup.mpr (List.contains_iff_mem.mp hv),
            List.mem_dedup.mpr (List.contains_iff_mem.mp hw)⟩,by simp [tripleRules]⟩))))
    have first : σ (atom false u v) = true := holds _ List.mem_cons_self
    have second : σ (atom false v w) = true := holds _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (board_exact g σ).mp boardModel _ used (by simp [first,second])
  | transport u v w =>
    obtain ⟨hu,both⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp both
    exact board_transfer_diff boardModel (List.contains_iff_mem.mp hu) (List.contains_iff_mem.mp hv)
      (List.contains_iff_mem.mp hw) (holds _ List.mem_cons_self)
      (holds _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | star u v w =>
    obtain ⟨live,star⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨hu,both⟩ := Bool.and_eq_true_iff.mp live
    obtain ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp both
    exact board_star_equal boardModel (List.contains_iff_mem.mp hu) (List.contains_iff_mem.mp hv)
      (List.contains_iff_mem.mp hw) star (holds _ List.mem_cons_self)
      (holds _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | imp a b =>
    exact supported (a,b) (List.contains_iff_mem.mp legal) (holds _ List.mem_cons_self)

def follows (g : ColourGraph) (probes : List Query) (clash : Nat) :
    List Test → List TraceStep → Bool
  | known,[] => known.contains (true,(clash,clash))
  | known,s::ss => (s.legal g probes && s.premises.all known.contains) &&
    follows g probes clash (s.result::known) ss

def closes (g : ColourGraph) (probes : List Query) (known : List Test)
    (steps : List TraceStep) (clash : Nat) : Bool :=
  g.1.contains clash && follows g probes clash known steps

private theorem follows_sound {g : ColourGraph} {probes : List Query} {σ : Nat → Bool}
    (base : (board g).eval σ = true)
    (supported : ∀ q ∈ probes, σ (atomOf q.1) = true → σ (atomOf (other q.2)) = true)
    {clash : Nat} (steps : List TraceStep) {known : List Test}
    (active : ∀ t ∈ known, σ (atomOf t) = true)
    (valid : follows g probes clash known steps = true) : σ (atom true clash clash) = true := by
  induction steps generalizing known with
  | nil => exact active _ (List.contains_iff_mem.mp valid)
  | cons step rest ih =>
    obtain ⟨tests,more⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨legal,premises⟩ := Bool.and_eq_true_iff.mp tests
    have new := trace_step_sound base supported step legal (fun t used => active _
      (List.contains_iff_mem.mp (List.all_eq_true.mp premises _ used)))
    exact ih (fun t used => (List.mem_cons.mp used).elim (fun eq => eq ▸ new) (active _)) more

theorem closes_contradiction {g : ColourGraph} {probes : List Query} {σ : Nat → Bool}
    (base : (board g).eval σ = true)
    (supported : ∀ q ∈ probes, σ (atomOf q.1) = true → σ (atomOf (other q.2)) = true)
    {known : List Test} (active : ∀ t ∈ known, σ (atomOf t) = true)
    {steps : List TraceStep} {clash : Nat} (checked : closes g probes known steps clash = true) : False := by
  obtain ⟨live,valid⟩ := Bool.and_eq_true_iff.mp checked
  have found := follows_sound base supported steps active valid
  rw [board_no_self_diff base (List.contains_iff_mem.mp live)] at found
  cases found

theorem rejects_via_trace {g : ColourGraph} {q : Query} {steps : List TraceStep} {clash : Nat}
    (checked : closes g [] [q.1,q.2] steps clash = true) : rejects (board g) q = true := by
  have rejected : HornSAT.solve (trial (board g) q) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,σ,model⟩ := (HornSAT.solve_eq_true_iff _).mp yes
    obtain ⟨first,second,base⟩ := trial_exact.mp model
    exact closes_contradiction base (fun _ used => False.elim (List.not_mem_nil used))
      (by
        intro t used
        simp only [List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl
        · exact first
        · exact second) checked
  simp [rejects,rejected]

theorem compiled_refutes_via_trace {g : ColourGraph} {t : Test} {probes : List Query}
    (listed : ∀ q ∈ probes, q ∈ combinations (targets g) ∧ rejects (board g) q = true)
    {steps : List TraceStep} {clash : Nat}
    (checked : closes g probes [other t] steps clash = true) :
    HornSAT.solve (negateTest (compiled g) t) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,σ,trialModel⟩ := (HornSAT.solve_eq_true_iff _).mp yes
  obtain ⟨assumption,model⟩ := negate_eval.mp trialModel
  exact closes_contradiction (compiled_keeps_board model)
    (fun q used => compiled_carries_implication (listed q used).1 (listed q used).2 model)
    (by
      intro k used
      obtain rfl := List.mem_singleton.mp used
      exact assumption) checked

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint