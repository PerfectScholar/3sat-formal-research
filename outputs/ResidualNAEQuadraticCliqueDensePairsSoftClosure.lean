import ResidualNAEQuadraticCliqueDensePairsSoftPaid

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open TrianglePacking (Triangle lane edges penalty baseline covered)

set_option maxHeartbeats 4400000

private theorem pad_clean (e : Energy) : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _

attribute [local irreducible] pad

private theorem triangle_charge (xs : List Coupling) :
    3*TrianglePacking.baseline (TrianglePacking.selected xs) ≤ 2*Budget.edgeMass xs := by
  have each (t : Triangle) : 3*lane t ≤ ((edges t).map penalty).sum := by
    have a : lane t ≤ penalty t.1 := min_le_left _ _
    have b : lane t ≤ penalty t.2.1 := (min_le_right _ _).trans (min_le_left _ _)
    have c : lane t ≤ penalty t.2.2 := (min_le_right _ _).trans (min_le_right _ _)
    simp only [edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have sum (ts : List Triangle) :
      3*baseline ts ≤ ((covered ts).map penalty).sum := by
    rw [covered,Recover.Articulation.sum_flat]
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have first := each t
      simp only [baseline,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have lower := edge_mass_subset (TrianglePacking.covered_nodup xs) (TrianglePacking.covered_inside xs)
  have total := sum (TrianglePacking.selected xs)
  have capacities (rs : List Coupling) : (rs.map TrianglePacking.penalty).sum = 2*Budget.edgeMass rs := by
    simp only [Budget.edgeMass]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,TrianglePacking.penalty] at ih ⊢
      omega
  rw [capacities] at total
  omega

theorem triangle_step_fixed (e : Energy) (floor : AboveFloor e) :
    TrianglePacking.step (pad e) = some (pad e) := by
  let ts := TrianglePacking.selected (pad e).2
  let g := TrianglePacking.slack (pad e) ts
  have gap : 2*strength (Budget.normalize e).2 ≤ g := gap_after_third e floor (triangle_charge _)
  have positive := magnitude_positive (Budget.normalize e).2
  have nonneg : ¬ g < 0 := by unfold strength at gap; omega
  have empty : TrianglePacking.pinsAt ts g (pad e).2 = [] := by
    have no : (pad e).2.filter (TrianglePacking.mark ts g) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr hit
      have test := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
      have fee := Nat.sub_le (TrianglePacking.penalty r) (TrianglePacking.credit ts r)
      have fee' : (TrianglePacking.surcharge ts r : Int) ≤ 2*(r.2.natAbs : Int) := by
        exact_mod_cast fee
      have w := every_edge_bound e hr
      omega
    simp only [TrianglePacking.pinsAt,no,List.map_nil]
  rw [TrianglePacking.step,ite_eq_right nonneg,empty]
  rfl

private theorem no_quartic (e : Energy) {v : Nat} (live : v ∈ liveNames (pad e).2) :
    (spokes v (pad e).2).length ≠ 4 := by
  intro four
  let k := (magnitude (Budget.normalize e).2).natAbs
  have kp : 0 < k := Int.natAbs_pos.mpr (magnitude_positive _).ne'
  have four' : (Dominance.incident v (pad e).2).length = 4 := by
    simpa only [spokes,List.length_map,Dominance.incident] using four
  have sum (xs : List Coupling) (sub : xs ⊆ (pad e).2) :
      Budget.edgeMass xs ≤ xs.length*(9*k) := by
    induction xs with
    | nil => simp [Budget.edgeMass]
    | cons r rs ih =>
      have row := every_edge_bound e (sub List.mem_cons_self)
      have head : r.2.natAbs ≤ 9*k := by
        have key : (strength (Budget.normalize e).2).natAbs = 9*k := Int.natAbs_mul 9 _
        rw [← key]
        have lower : 0 ≤ strength (Budget.normalize e).2 := by
          have h := magnitude_positive (Budget.normalize e).2
          unfold strength
          omega
        exact_mod_cast (row.trans_eq (Int.natAbs_of_nonneg lower).symm)
      have tail := ih (fun p hp => sub (List.mem_cons_of_mem _ hp))
      change r.2.natAbs + Budget.edgeMass rs ≤ (rs.length+1)*(9*k)
      rw [Nat.add_mul,Nat.one_mul]
      omega
  have upper := sum (Dominance.incident v (pad e).2) (fun r hr => (List.mem_filter.mp hr).1)
  rw [four'] at upper
  have lower := incident_mass e live
  change 39*k ≤ _ at lower
  omega

theorem paid_pass_fixed (e : Energy) (floor : AboveFloor e) :
    PaidCore.pass (some (pad e)) = some (pad e) := by
  have gap := gap_after_third e floor (charge := 0) (by omega)
  have k := magnitude_positive (Budget.normalize e).2
  have high : ¬ (pad e).1 < Budget.floor (pad e).2 := by unfold strength at gap; omega
  have basic : Budget.step (pad e) = some (pad e) := by
    rw [Budget.step,ite_eq_right high,no_budget_pins e floor]
    rfl
  have affine : Iteration.tick (pad e) = pad e := by
    cases found : Iteration.advance (pad e) with
    | none => simp [Iteration.tick,found]
    | some r =>
      obtain ⟨_,_⟩ := r
      obtain ⟨nonempty,profile⟩ := Iteration.picked_profile (Iteration.advance_data found).1
      obtain ⟨v,vs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
      obtain ⟨live,four⟩ := profile v List.mem_cons_self
      exact (no_quartic e live four).elim
  have dom : Dominance.tick (pad e) = pad e := by
    simp [Dominance.tick,dominance_refuses]
  simp only [PaidCore.pass,ParityCore.pass,TrianglePacking.pass,Dominance.pass,Alternating.pass,
    Option.bind_some,paid_step_fixed e floor,parity_step_fixed e floor,triangle_step_fixed e floor,
    Option.map_some,dom,basic,affine]

theorem paid_close_fixed (e : Energy) (floor : AboveFloor e) : PaidCore.close (pad e) = some (pad e) := by
  unfold PaidCore.close
  rw [Fixed.normalize_id (pad_clean e),
    Function.iterate_fixed (paid_pass_fixed e floor)]

theorem paid_run_undecided (e : Energy) (floor : AboveFloor e) : PaidCore.run (pad e) = none := by
  have h := live_count e
  have width : 16 ≤ (owners (Budget.normalize e).2).length := by simp [owners]
  have long : ¬ (liveNames (pad e).2).length ≤ 4 := by omega
  rw [PaidCore.run,paid_close_fixed e floor]
  simp [Alternating.finish,Iteration.terminal,Iteration.terminalWithin,long]

#print axioms triangle_step_fixed
#print axioms paid_pass_fixed
#print axioms paid_close_fixed
#print axioms paid_run_undecided

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
