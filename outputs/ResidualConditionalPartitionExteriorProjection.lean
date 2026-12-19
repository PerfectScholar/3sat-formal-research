import ResidualConditionalPartitionExteriorFrame

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (rewrite signedValue)

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private def recovered : Switch :=
  (0,[(3,3,false),(4,3,false)],[(1,1,false),(2,1,false)])

set_option maxHeartbeats 17000000 in
private theorem recovered_shell : Recovery.recoverAt (deficientRaw,0) = some recovered := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem small_recovered (v : Nat) (used : v ∈ names recovered) : v < 5 := by
  simp [names,recovered] at used
  omega

private theorem small_fixed (v : Nat) (used : v ∈ names bottleneck) : v < 5 := by
  simp [names,bottleneck] at used
  omega

private theorem rewrite_exterior {s : Switch} {ks : Keys}
    (small : ∀ v ∈ names s,v < 5) (keep : ks ⊆ names s) (b : Bool) (l : Literal Nat) :
    SignedPropagationSubstitution.rename (substAt s ks b) (exterior l.1,l.2) =
      (exterior l.1,l.2) := by
  have off : exterior l.1 ∉ names s := fun used => by
    have h := small _ used
    unfold exterior at h
    omega
  have own := chosen_outside keep b off
  simp [SignedPropagationSubstitution.rename,substAt,own,signedValue]

private theorem exterior_image_same (f : CNF Nat) (b : Bool) {ks ls : Keys}
    (one : ks ⊆ names recovered) (two : ls ⊆ names bottleneck) :
    image recovered ks b (f.relabel exterior) = image bottleneck ls b (f.relabel exterior) := by
  have off : 0 ∉ (f.relabel exterior).vars := by
    rw [CNF.vars_relabel]
    intro h
    obtain ⟨v,_,hv⟩ := List.mem_map.mp h
    unfold exterior at hv
    omega
  have pres : (f.relabel exterior).restrict 0 b = f.relabel exterior :=
    CNF.restrict_eq_self_of_notMem_vars off
  unfold image
  change rewrite (substAt recovered ks b) ((f.relabel exterior).restrict 0 b) =
    rewrite (substAt bottleneck ls b) ((f.relabel exterior).restrict 0 b)
  rw [pres]
  unfold rewrite
  congr 1
  apply List.map_congr_left
  intro r used
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp used
  change (List.map _ ((c : Clause Nat).map (fun l => (exterior l.1,l.2)))) =
    (List.map _ (c.map (fun l => (exterior l.1,l.2))))
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro l _
  exact (rewrite_exterior small_recovered one b l).trans (rewrite_exterior small_fixed two b l).symm

private theorem image_app (s : Switch) (ks : Keys) (b : Bool) (f g : CNF Nat) :
    image s ks b (f ++ g) = image s ks b f ++ image s ks b g := by
  simp [image,CNF.restrict,rewrite,List.filter_append,List.map_append]

private theorem tidy_app (f g : CNF Nat) : tidy (f ++ g) = tidy f ++ tidy g := List.map_append

private theorem actual_shell_empty (b : Bool) :
    tidy (image recovered (finishPhase recovered (Rectangular.shared recovered) b) b deficientRaw.2) = [] := by
  cases b <;> decide +kernel

private theorem fixed_shell_empty (b : Bool) :
    tidy (image bottleneck (finishPhase bottleneck (Rectangular.shared bottleneck) b) b deficientRaw.2) = [] :=
  phase_range [] (finish_valid (Rectangular.shared_partial bottleneck) b)

private theorem phase_image_same (f : CNF Nat) (b : Bool) :
    tidy (image recovered (finishPhase recovered (Rectangular.shared recovered) b) b (shell f)) =
      tidy (image bottleneck (finishPhase bottleneck (Rectangular.shared bottleneck) b) b (shell f)) := by
  simp only [shell,image_app,tidy_app,actual_shell_empty,fixed_shell_empty,List.nil_append]
  exact congrArg tidy (exterior_image_same f b
    (finish_valid (Rectangular.shared_partial recovered) b).1
    (finish_valid (Rectangular.shared_partial bottleneck) b).1)

theorem automatic_residual_fixed {f : CNF Nat} (free : PairExtends f) :
    compactAt (raw f) = some (compile f) := by
  unfold compactAt partialProjectAt
  rw [automatic_recovery_fixed free,recovered_shell]
  exact congrArg some (Prod.ext (phase_image_same f false) (phase_image_same f true))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range
