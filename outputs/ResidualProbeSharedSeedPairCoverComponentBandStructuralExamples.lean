import ResidualProbeSharedSeedPairCoverComponentBandStructuralStall
import ResidualProbeSharedSeedPairCoverComponentBandOracleLimit

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall

open TwinQuotient (weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open ComplementJoin (complement totalCost)

set_option maxHeartbeats 1500000

private def control : Edges :=
  RookInducedClaw.edges 0 ++ RookInducedClaw.edges 4 ++ [(8,9)] ++
    ([8,9].flatMap fun h => (List.range 8).map (h, ·)) ++
    [(8,10),(8,11),(8,12),(9,13),(9,14),(9,15)]

private def bank : List Nat := [10,11,12,13,14,15]
private def pool (x : Nat) : List Nat := bank.filter fun z => (complement control).contains (x,z)
private def weightTable : Edges := (TriangleFreeHard.unitQuery (control,0)).1.2

private theorem bank_reservoir : Reservoir 1 control bank := by
  have independent : bank.all (fun x => bank.all fun y => !(adjacent control x y)) = true := by
    decide +kernel
  have abound : (vertices control).all (fun x => decide (2 < (pool x).length)) = true := by
    decide +kernel
  refine ⟨?_,?_⟩
  · intro x hx y hy _ edge
    have check := List.all_eq_true.mp (List.all_eq_true.mp independent x hx) y hy
    rw [WeightedTwins.adjacent_iff.mpr edge] at check
    contradiction
  · intro x hx
    have unique : bank.Nodup := by decide +kernel
    exact ⟨pool x,unique.filter _,decide_eq_true_eq.mp (List.all_eq_true.mp abound x hx),by
      intro z hz
      obtain ⟨inBank,edge⟩ := List.mem_filter.mp hz
      exact ⟨inBank,List.contains_iff_mem.mp edge⟩⟩

private theorem linked : Components.split control = [control] := by
  decide +kernel

private theorem nonempty : control ≠ [] := by decide +kernel

private theorem left_claw : RookInducedClaw.Occurs control 0 := by
  refine ⟨fun e edge => by simp only [control,List.mem_append,edge,true_or],?_⟩
  have check : [1,2,3].all (fun x => [1,2,3].all fun y => !adjacent control x y) = true := by
    decide +kernel
  intro x hx y hy xAbove yAbove _ observed
  have xLeaf : x ∈ ([1,2,3] : List Nat) := by
    have bounds := RookInducedClaw.mem_names.mp hx
    simp
    omega
  have yLeaf : y ∈ ([1,2,3] : List Nat) := by
    have bounds := RookInducedClaw.mem_names.mp hy
    simp
    omega
  have absent := List.all_eq_true.mp (List.all_eq_true.mp check x xLeaf) y yLeaf
  rw [WeightedTwins.adjacent_iff.mpr observed] at absent
  contradiction

private theorem right_claw : RookInducedClaw.Occurs control 4 := by
  refine ⟨fun e edge => by simp only [control,List.mem_append,edge,true_or,or_true],?_⟩
  have check : [5,6,7].all (fun x => [5,6,7].all fun y => !adjacent control x y) = true := by
    decide +kernel
  intro x hx y hy xAbove yAbove _ observed
  have xLeaf : x ∈ ([5,6,7] : List Nat) := by
    have bounds := RookInducedClaw.mem_names.mp hx
    simp
    omega
  have yLeaf : y ∈ ([5,6,7] : List Nat) := by
    have bounds := RookInducedClaw.mem_names.mp hy
    simp
    omega
  have absent := List.all_eq_true.mp (List.all_eq_true.mp check x xLeaf) y yLeaf
  rw [WeightedTwins.adjacent_iff.mpr observed] at absent
  contradiction

private theorem separate_claws :
    ∀ x ∈ RookInducedClaw.names 0, ∀ y ∈ RookInducedClaw.names 4, x ≠ y ∧ ¬ Adjoins control x y := by
  have check : (RookInducedClaw.names 0).all (fun x =>
    (RookInducedClaw.names 4).all fun y => !adjacent control x y) = true := by decide +kernel
  intro x hx y hy
  refine ⟨?_,?_⟩
  · have xl := RookInducedClaw.mem_names.mp hx
    have yr := RookInducedClaw.mem_names.mp hy
    omega
  · intro edge
    have off := List.all_eq_true.mp (List.all_eq_true.mp check x hx) y hy
    rw [WeightedTwins.adjacent_iff.mpr edge] at off
    contradiction

theorem structural_control_stalls {b : Nat} (enough : 3 ≤ b) (below : b < 16) :
    Combined.run 1 0 ((control,weightTable),b) = (some none,[(control,(0,16))]) ∧
      Combined.portfolio 1 0 ((control,weightTable),b) = none := by
  have total : totalCost ((control,weightTable),0) = 16 := by decide +kernel
  have unpriced := local_price_declines (weights := weightTable) left_claw right_claw separate_claws
  have unit : ∀ x ∈ vertices control, readWeight weightTable x = 1 :=
    fun _ => TriangleFreeHard.unit_weight (q := (control,0))
  have lower : 9 ≤ totalCost ((control,weightTable),0) := by rw [total]; decide
  have upper : b < totalCost ((control,weightTable),0) := total.symm ▸ below
  have stalled := unit_structural_stall (width := 0) bank_reservoir linked nonempty unpriced unit
    (width_zero_declines linked left_claw right_claw separate_claws weightTable) lower enough upper
  simpa only [total] using stalled

theorem structural_control_has_cover : weightedWithin ((control,weightTable),4) := by
  let selected : Finset Nat := {0,4,8,9}
  have checked : control.all (fun e => decide (e.1 ∈ selected ∨ e.2 ∈ selected)) = true := by
    decide +kernel
  exact ⟨selected,fun e edge => decide_eq_true_eq.mp (List.all_eq_true.mp checked e edge),
    by decide +kernel⟩

private theorem four_required (b : Nat) (possible : weightedWithin ((control,weightTable),b)) : 4 ≤ b := by
  change weightedWithin (TriangleFreeHard.unitQuery (control,b)) at possible
  obtain ⟨s,hit,bill⟩ := (TriangleFreeHard.unit_exact (control,b)).mp possible
  let pay (x y : Nat) := if x ∈ s then x else y
  have paid (x y : Nat) (edge : (x,y) ∈ control) : pay x y ∈ s := by
    unfold pay
    split
    · assumption
    · exact (hit (x,y) edge).resolve_left ‹x ∉ s›
  have inside (x y : Nat) (h : x ≤ y) : x ≤ pay x y ∧ pay x y ≤ y := by
    unfold pay
    split <;> omega
  have p₀ := inside 0 1 (by decide)
  have p₄ := inside 4 5 (by decide)
  have p₈ := inside 8 10 (by decide)
  have p₉ := inside 9 13 (by decide)
  have never₀₄ : pay 0 1 ≠ pay 4 5 := by omega
  have never₀₈ : pay 0 1 ≠ pay 8 10 := by omega
  have never₀₉ : pay 0 1 ≠ pay 9 13 := by omega
  have never₄₈ : pay 4 5 ≠ pay 8 10 := by omega
  have never₄₉ : pay 4 5 ≠ pay 9 13 := by omega
  have never₈₉ : pay 8 10 ≠ pay 9 13 := by
    unfold pay
    split <;> split <;> decide +kernel
  let four : Finset Nat := {pay 0 1,pay 4 5,pay 8 10,pay 9 13}
  have count : four.card = 4 := by
    simp [four,Finset.card_insert_of_notMem,never₀₄,never₀₈,never₀₉,never₄₈,never₄₉,never₈₉]
  have subset : four ⊆ s := by
    simp only [four,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨paid 0 1 (by decide +kernel),paid 4 5 (by decide +kernel),
      paid 8 10 (by decide +kernel),paid 9 13 (by decide +kernel)⟩
  have total := Finset.card_le_card subset
  change s.card ≤ b at bill
  omega

theorem structural_control_opposite_answers :
    ¬ weightedWithin ((control,weightTable),3) ∧ weightedWithin ((control,weightTable),4) ∧
      Combined.portfolio 1 0 ((control,weightTable),3) = none ∧
      Combined.portfolio 1 0 ((control,weightTable),4) = none := by
  refine ⟨fun yes => (by decide : ¬ 4 ≤ 3) (four_required 3 yes),structural_control_has_cover,
    (structural_control_stalls (by decide) (by decide : 3 < 16)).2,
    (structural_control_stalls (by decide) (by decide : 4 < 16)).2⟩

theorem structural_control_any_budget_trials {b : Nat} (inside : 3 ≤ b ∧ b < 16)
    (queries : List Nat) :
    let outcome := queries.foldl
      (fun s : Response => fun t => s.1.elim
        (respond b (0,0) s.2 t (ComponentBands.portfolio 1 0 ((control,weightTable),t))) (fun _ => s))
      (none,(control,(0,16)))
    outcome.1 = none ∧ outcome.2.1 = control ∧
      outcome.2.2.1 ≤ 3 ∧ 16 ≤ outcome.2.2.2 := by
  have total : totalCost ((control,weightTable),0) = 16 := by decide +kernel
  have cert : Certified (control,weightTable) (3,16) := by
    refine ⟨?_,fun t yes => (by decide : 3 ≤ 4).trans (four_required t yes)⟩
    exact total ▸ full_cover (control,weightTable)
  have unpriced := catalog_unpriced bank_reservoir linked
    (local_price_declines (weights := weightTable) left_claw right_claw separate_claws)
  have unit : ∀ x ∈ vertices control, readWeight weightTable x = 1 :=
    fun _ => TriangleFreeHard.unit_weight (q := (control,0))
  have quiet (t : Nat) (low : 3 ≤ t) (high : t < 16) :
      ComponentBands.portfolio 1 0 ((control,weightTable),t) = none := by
    have enough : t < totalCost ((control,weightTable),0) := total.symm ▸ high
    exact base_declines bank_reservoir nonempty enough unpriced
      (unit_older_declines nonempty low unit (width_zero_declines linked left_claw right_claw separate_claws _ _))
  exact arbitrary_trial_list_cannot_resolve (enclosing := (0,16)) (fun _ _ => ComponentBands.portfolio_exact)
    cert quiet inside ⟨by decide,le_rfl⟩ queries

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall
