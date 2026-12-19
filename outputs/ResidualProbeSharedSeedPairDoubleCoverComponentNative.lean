import ResidualProbeSharedSeedPairDoubleCoverComponentBound

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Q := encPair Es N
private abbrev Ps := encList Es
private abbrev Packet := encPair Ps N

theorem first_budget_poly : ComputableInPolyTime firstBudget Es N :=
  binary_div' (binary_add' (unary_to_binary.comp relaxation_poly) (const 1)) (const 2)

theorem component_limit_poly :
    ComputableInPolyTime (fun p : Edges × Nat => componentLimit p.1 p.2) Q N := by
  let active := unary_to_binary.comp ((length_list N).comp (vertices_poly.comp (fst Es N)))
  let allowance := binary_div'
    (binary_add' (unary_to_binary.comp (relaxation_poly.comp (fst Es N))) (snd Es N)) (const 2)
  exact ((binary_le' active allowance).ite active allowance).of_enc_eq (fun p => by
    unfold componentLimit
    by_cases h : (vertices p.1).length ≤ (relaxation p.1+p.2)/2
    · simp [h]
    · simp [h,Nat.min_eq_right (Nat.le_of_not_ge h)])

theorem total_relaxation_poly : ComputableInPolyTime totalRelaxation Ps N :=
  binary_sum.comp (map (unary_to_binary.comp relaxation_poly))

def initialForest (q : SearchQuery) : Option (List Edges × Nat) :=
  let parts := Components.split q.1
  let lower := totalRelaxation parts
  if lower ≤ 2*q.2 then some (parts,2*q.2-lower) else none

theorem initial_forest_poly : ComputableInPolyTime initialForest Q (encOption Packet) := by
  let prepare := (Components.split_poly.comp (fst Es N)).prod (snd Es N)
  let parts := fst Ps N
  let lower := total_relaxation_poly.comp parts
  let doubled := binary_add' (snd Ps N) (snd Ps N)
  let funded : ComputableInPolyTime (fun p : List Edges × Nat =>
      if totalRelaxation p.1 ≤ p.2+p.2 then some (p.1,p.2+p.2-totalRelaxation p.1) else none)
      Packet (encOption Packet) :=
    ((binary_le' lower doubled).ite ((optionSome Packet).comp (parts.prod (binary_sub' doubled lower))) (const none)).of_enc_eq
      (fun p => by simp)
  exact (funded.comp prepare).of_enc_eq (fun q => by simp [initialForest,Nat.two_mul])

theorem solve_factored_uses_initial (q : SearchQuery) :
    solveFactoredMeasured q = (initialForest q).elim (false,0) (fun p => spend p.1 p.2) := by
  by_cases room : totalRelaxation (Components.split q.1) ≤ 2*q.2 <;>
    simp [initialForest,solveFactoredMeasured,room]

def budgetSchedule (g : Edges) (limit : Nat) : List Nat :=
  (List.range ((vertices g).length+1)).filter fun k => decide (firstBudget g ≤ k) && decide (k ≤ limit)

theorem budget_schedule_poly :
    ComputableInPolyTime (fun p : Edges × Nat => budgetSchedule p.1 p.2) Q (encList N) := by
  let active := (length_list N).comp (vertices_poly.comp (fst Es N))
  let candidates := unary_range' (unary_add' active (const 1))
  let packet := fst Q U
  let candidate := unary_to_binary.comp (snd Q U)
  let floor := first_budget_poly.comp ((fst Es N).comp packet)
  let limit := (snd Es N).comp packet
  have selected := filterWithInput
    (test := fun (p : Edges × Nat) k => decide (firstBudget p.1 ≤ k) && decide (k ≤ p.2))
    candidates (bool_and' (binary_le' floor candidate) (binary_le' candidate limit))
  exact ((map unary_to_binary).comp selected).of_enc_eq (fun p => by simp [budgetSchedule,Function.comp_def])

theorem budget_schedule_mem {g : Edges} {limit k : Nat} :
    k ∈ budgetSchedule g limit ↔ firstBudget g ≤ k ∧ k ≤ limit ∧ k ≤ (vertices g).length := by
  simp only [budgetSchedule,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem budget_schedule_length_le (g : Edges) (limit : Nat) :
    (budgetSchedule g limit).length ≤ (vertices g).length+1 := by
  unfold budgetSchedule
  simpa only [List.length_range] using List.length_filter_le (l := List.range ((vertices g).length+1))
    (p := fun k => decide (firstBudget g ≤ k) && decide (k ≤ limit))

theorem component_schedule_records_probe (g : Edges) (remaining : Nat) {j : Nat}
    (inRange : j < componentLimit g remaining+1-firstBudget g) :
    firstBudget g+j ∈ budgetSchedule g (componentLimit g remaining) := by
  have cap : componentLimit g remaining ≤ (vertices g).length := min_le_left _ _
  rw [budget_schedule_mem]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch
