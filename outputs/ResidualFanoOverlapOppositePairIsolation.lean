import ResidualFanoOverlapPhaseCofactorSaturationNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation.Isolated

open Cslib.Logic.PL

set_option maxHeartbeats 1700000

def one (p : Plan) (l : Literal Nat) : CNF Nat := basis (plant (p,l)) [l]

structure Profiles (p : Plan) : Prop where
  live : ∀ l ∈ p.1.2,(one p l).Satisfiable
  varies : ∀ l ∈ p.1.2,∀ m ∈ p.1.2,m ≠ l →
    ∃ a, (one p l).eval a = true ∧ a m.1 ≠ m.2

def selfImplications (keys : Clause Nat) : CNF Nat := keys.map fun l => [l.negate,l]

theorem selfImplications_true {keys : Clause Nat} {r : Clause Nat} (row : r ∈ selfImplications keys)
    (a : Nat → Bool) : r.eval a = true := by
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp row
  cases h : l.eval a <;> simp [Clause.eval_cons,Clause.eval_nil,h]

private theorem extend_model {p : Plan} {old : State} (sub : old ⊆ selfImplications p.1.2)
    {l : Literal Nat} {a : Nat → Bool} (h : (one p l).eval a = true) :
    (one (extend (p,old)) l).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r seen
  rcases List.mem_append.mp seen with existing | active
  · rcases List.mem_append.mp existing with pref | unit
    · rcases List.mem_append.mp pref with base | seed
      · rcases List.mem_append.mp base with orig | learned
        · exact (CNF.eval_eq_true_iff ..).mp h r
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ orig)))
        · exact selfImplications_true (sub learned) a
      · exact (CNF.eval_eq_true_iff ..).mp h r
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ seed)))
    · exact (CNF.eval_eq_true_iff ..).mp h r
        (List.mem_append_left _ (List.mem_append_right _ unit))
  · exact (CNF.eval_eq_true_iff ..).mp h r (List.mem_append_right _ active)

theorem profiles_extend {p : Plan} {old : State} (profiles : Profiles p)
    (sub : old ⊆ selfImplications p.1.2) : Profiles (extend (p,old)) := by
  constructor
  · intro l included
    obtain ⟨a,model⟩ := profiles.live l included
    exact ⟨a,extend_model sub model⟩
  · intro l h m k diff
    obtain ⟨a,model,breaks⟩ := profiles.varies l h m k diff
    exact ⟨a,extend_model sub model,breaks⟩

theorem only_seed_marked {p : Plan} (binary : Binary p) (profiles : Profiles p)
    {l : Literal Nat} (key : l ∈ p.1.2) : close (plant (p,l)) ⊆ [l] := by
  let trialPlan := plant (p,l)
  have short : Binary trialPlan := plant_binary binary l
  have post : step trialPlan [l] ⊆ [l] := by
    intro m used
    obtain ⟨live,because⟩ := List.mem_filter.mp used
    rcases Bool.or_eq_true_iff.mp because with old | forced
    · exact List.contains_iff_mem.mp old
    by_contra missing
    have diff : m ≠ l := fun h => missing (List.mem_singleton.mpr h)
    obtain ⟨a,model,breaks⟩ := profiles.varies l key m live diff
    exact breaks ((unitForced_exact (basis_binary short [l]) m).mp forced a model)
  have h (n : Nat) : (step trialPlan)^[n] [] ⊆ [l] := by
    induction n with
    | zero => exact List.nil_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => post (step_mono short ih h)
  exact h _

theorem every_trial_feasible {p : Plan} (binary : Binary p) (profiles : Profiles p)
    {l : Literal Nat} (key : l ∈ p.1.2) : (explore (p,l)).2 = true := by
  obtain ⟨a,model⟩ := profiles.live l key
  have marked := only_seed_marked binary profiles key
  have inside : tested (p,l) ⊆ one p l :=
    basis_cross (p := plant (p,l)) (q := plant (p,l)) (fun _ h => h) rfl marked
  exact (explore_feasible binary l).mpr ⟨a,model_of_subset inside model⟩

theorem discover_only_self_implications {p : Plan} (binary : Binary p) (profiles : Profiles p) :
    discover p ⊆ selfImplications p.1.2 := by
  intro r found
  obtain ⟨l,hl,output⟩ := List.mem_flatMap.mp found
  rcases emission_mem.mp output with ⟨rejected,_⟩ | ⟨m,known,rfl⟩
  · rw [every_trial_feasible binary profiles hl] at rejected
    contradiction
  · obtain rfl := List.mem_singleton.mp (only_seed_marked binary profiles hl known)
    exact List.mem_map_of_mem hl

theorem saturate_only_self_implications {p : Plan} (binary : Binary p) (profiles : Profiles p) :
    saturate p ⊆ selfImplications p.1.2 := by
  have rounds (n : Nat) : (tick (setup p))^[n] [] ⊆ selfImplications p.1.2 := by
    induction n with
    | zero => exact List.nil_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro r added
      let s := (tick (setup p))^[n] []
      have short : ∀ row ∈ s,row.length ≤ 2 := by
        intro row hr
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp (ih hr)
        exact Nat.le_refl 2
      rcases ((tick_mem (w := setup p) (s := s)).mp added).2 with old | new
      · exact ih old
      · exact discover_only_self_implications (extend_binary binary short) (profiles_extend profiles ih) new
  exact rounds _

theorem saturated_rows_publicly_true {p : Plan} (binary : Binary p) (profiles : Profiles p) (a : Nat → Bool) :
    (saturate p).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr
    (fun _ hr => selfImplications_true (saturate_only_self_implications binary profiles hr) a)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation.Isolated
