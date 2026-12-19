import ResidualScopePairLift
import ResidualScopeConsistencyGreatest

/-! Replay small subfamilies and share overlap signatures in exact fixed-point checks. -/
namespace CanonicalResidual.ScopePairLift

open SameScopeTrim (Table value)
open ScopeConsistency (Tables Names Word Subtable close emptyTable agrees supported retain)

def shared (t u : Table) : Names := t.1.filter u.1.contains

def signature (t : Table) (xs : Names) (w : Word) : Word := xs.map (value t.1 w)

theorem agrees_signatures (t u : Table) (w z : Word) :
    agrees t u w z = true ↔ signature t (shared t u) w = signature u (shared t u) z := by
  have common (v : Nat) : v ∈ shared t u ↔ v ∈ t.1 ∧ v ∈ u.1 := by
    simp only [shared,List.mem_filter,List.contains_iff_mem]
  rw [ScopeConsistency.agrees_exact]
  constructor
  · intro each
    exact List.map_congr_left (fun v hv => each v ((common v).mp hv).1 ((common v).mp hv).2)
  · intro eq v hv hu
    have found := List.getElem?_idxOf ((common v).mpr ⟨hv,hu⟩)
    have bit := congrArg (fun (xs : Word) => xs[(shared t u).idxOf v]?) eq
    simpa only [signature,List.getElem?_map,found,Option.map_some,Option.some.injEq] using bit

def projections (t u : Table) : Names × List Word :=
  let xs := shared t u
  (xs,u.2.map (signature u xs))

theorem projections_exact (t u : Table) (w : Word) :
    (projections t u).2.contains (signature t (projections t u).1 w) = true ↔
      ∃ z ∈ u.2, agrees t u w z = true := by
  simp only [projections,List.contains_iff_mem,List.mem_map,agrees_signatures]
  exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

def pass (ts : Tables) : Tables := ts.map fun t =>
  let projected := ts.map (projections t)
  (t.1,t.2.filter (fun w => projected.all (fun p => p.2.contains (signature t p.1 w))))

theorem pass_eq (ts : Tables) : pass ts = ScopeConsistency.step ts := by
  unfold pass ScopeConsistency.step
  apply List.map_congr_left
  intro t _
  apply Prod.ext
  · rfl
  · apply List.filter_congr
    intro w _
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.forall_mem_map,projections_exact,ScopeConsistency.supported_exact]

theorem pass_iterate (n : Nat) (ts : Tables) : (pass^[n]) ts = (ScopeConsistency.step^[n]) ts := by
  rw [show pass = ScopeConsistency.step from funext pass_eq]

private def CoveredBy (us stable : Tables) : Prop := ∀ t ∈ us, ∃ b ∈ stable, Subtable b t

private theorem cover_step {us stable : Tables} (fixed : ScopeConsistency.step stable = stable)
    (cover : CoveredBy us stable) : CoveredBy (ScopeConsistency.step us) stable := by
  intro updated used
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
  obtain ⟨b,hb,names,words⟩ := cover t ht
  refine ⟨b,hb,names,fun w hw => List.mem_filter.mpr ⟨words hw,?_⟩⟩
  apply (ScopeConsistency.supported_exact ..).mpr
  intro u hu
  obtain ⟨c,hc,same,subset⟩ := cover u hu
  obtain ⟨z,hz,good⟩ := (ScopeConsistency.step_fixed_iff stable).mp fixed b hb w hw c hc
  exact ⟨z,subset hz,by simpa only [agrees,names,same] using good⟩

theorem sparse_rejects {us ts : Tables} (sub : us ⊆ lift ts) {n : Nat}
    (bad : emptyTable ((pass^[n]) us) = true) : reject ts = true := by
  let stable := close (lift ts)
  have base : CoveredBy us stable := fun t ht =>
    ScopeConsistency.aligned_left (ScopeConsistency.close_below (lift ts)) (sub ht)
  have retained : CoveredBy ((ScopeConsistency.step^[n]) us) stable := by
    clear bad
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact cover_step (ScopeConsistency.close_fixed _) ih
  rw [pass_iterate] at bad
  obtain ⟨t,ht,dead⟩ := List.any_eq_true.mp bad
  obtain ⟨b,hb,_,smaller⟩ := retained t ht
  have none := List.isEmpty_iff.mp dead
  have empty : b.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
    have seen := smaller hw
    simp [none] at seen
  exact List.any_eq_true.mpr ⟨b,hb,by simp [empty]⟩

theorem rejects_of_pass_fixed {ts : Tables} (fixed : pass (lift ts) = lift ts) :
    reject ts = emptyTable (lift ts) := by
  rw [pass_eq] at fixed
  rw [reject,ScopeConsistency.close_of_fixed fixed]

end CanonicalResidual.ScopePairLift
