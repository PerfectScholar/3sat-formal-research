import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutCounting
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominanceCutLower
import ResidualChoiceFrontierMajorityValueSplitTerminalCutLower

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut

open SignedSharing (Triple)
set_option maxHeartbeats 1300000

private def outward : Query := ([(0,2,3),(1,2,4),(1,5,6),(0,5,7)],0,1)
def inward : Query := ([(0,2,3),(2,1,4),(1,5,6),(5,0,7)],0,1)
private def reverseInward : Query := (inward.1,1,0)

theorem same_row_scopes :
    outward.1.map (fun r => (Pivot.rowNames r).toFinset) =
      inward.1.map (fun r => (Pivot.rowNames r).toFinset) := by decide

theorem outward_layer : passes outward (ball outward 1) = true := by decide

theorem inward_satisfiable : Pinned inward := by
  refine ⟨fun x => x != 1 && x != 6,?_,rfl,rfl⟩
  intro r hr
  simp only [inward,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl rfl

private theorem both_layers_blocked (q : Query) (lo : q.2.2 ∈ ball q 2)
    {first second : Triple} (listed₀ : first ∈ q.1) (listed₁ : second ∈ q.1)
    (reject₀ : rowCheck (ball q 0) first = false)
    (reject₁ : rowCheck (ball q 1) second = false) :
    finds q = false := by
  apply Bool.eq_false_iff.mpr
  rintro h
  obtain ⟨i,_,hit⟩ := (finds_exact q).mp h
  obtain ⟨absent,rows⟩ := passes_exact.mp hit
  rcases i with _ | i
  · have bad := rows first listed₀
    rw [reject₀] at bad
    contradiction
  · rcases i with _ | i
    · have bad := rows second listed₁
      rw [reject₁] at bad
      contradiction
    · exact absent (ball_nested q (by omega) lo)

theorem inward_declines_both_starts :
    finds inward = false ∧ finds reverseInward = false := by
  constructor
  · exact both_layers_blocked inward (by decide)
      (first := (0,2,3)) (second := (2,1,4)) (by decide) (by decide) (by decide) (by decide)
  · exact both_layers_blocked reverseInward (by decide)
      (first := (1,5,6)) (second := (5,0,7)) (by decide) (by decide) (by decide) (by decide)

theorem outward_shortcut (cap : Nat) : solve cap outward = some true := by
  have found := (finds_exact outward).mpr ⟨1,by decide,outward_layer⟩
  simp [solve,found]

private theorem disjoint_row_avoids_zero {n : Nat} {r : Triple}
    (used : r ∈ (Dominance.Checkpoint.input n).1) :
    r.1 ≠ 0 ∧ r.2.1 ≠ 0 ∧ r.2.2 ≠ 0 := by
  let b (i k : Nat) := 5*i+2+k
  change r ∈ ((List.finRange n).map fun (i : Fin n) => (b i.1 0,b i.1 1,b i.1 2)) ++
    ((List.finRange n).flatMap fun (i : Fin n) => [(b i.1 3,b i.1 0,b i.1 1),(b i.1 4,b i.1 0,b i.1 2)]) at used
  rcases List.mem_append.mp used with first | other
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
    dsimp [b]
    omega
  · obtain ⟨i,_,shape⟩ := List.mem_flatMap.mp other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at shape
    rcases shape with rfl | rfl <;> (dsimp [b]; omega)

theorem checkpoint_radius_zero (n : Nat) :
    passes (Dominance.Checkpoint.input n) (ball (Dominance.Checkpoint.input n) 0) = true := by
  apply passes_exact.mpr
  refine ⟨by simp [ball,Dominance.Checkpoint.input],?_⟩
  intro r listed
  obtain ⟨a,b,_⟩ := disjoint_row_avoids_zero listed
  apply (rowCheck_exact ..).mpr
  exact .inl (by change ([0] : List Nat).contains r.1 = [0].contains r.2.1; simp [a,b])

theorem bypasses_exponential_cut {n cap : Nat} (short : cap < 2^n) :
    solve cap (Dominance.Checkpoint.input n) = some true ∧
      Dominance.solve cap (Dominance.Checkpoint.input n) = none := by
  have found := (finds_exact _).mpr ⟨0,Nat.zero_le _,checkpoint_radius_zero n⟩
  exact ⟨by simp [solve,found],Dominance.Checkpoint.actual_solver_declines short⟩

theorem parallel_radius_zero (n : Nat) : passes (parallelPaths n) (ball (parallelPaths n) 0) = true := by
  apply passes_exact.mpr
  refine ⟨by simp [ball,parallelPaths],?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  apply (rowCheck_exact ..).mpr
  right
  change ([0] : List Nat).contains (i+2) = [0].contains 1
  simp

theorem bypasses_cut_size_limit {n : Nat} (large : 3 ≤ n) (cap : Nat) :
    solve cap (parallelPaths n) = some true ∧ TerminalCut.decide (parallelPaths n) = none ∧
      ∀ marks, Cut (parallelPaths n) marks → n ≤ marks.length := by
  have found := (finds_exact _).mpr ⟨0,Nat.zero_le _,parallel_radius_zero n⟩
  exact ⟨by simp [solve,found],parallelPaths_declines large,fun _ => parallelPaths_cut_lower⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut
