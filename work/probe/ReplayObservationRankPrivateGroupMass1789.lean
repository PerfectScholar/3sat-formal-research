import ResidualAffineObservationRankPrivateGroupMassNative
import ReplayObservationRankPrivateDirection1788
import Batteries.Tactic.OpenPrivate

/-! Use the previous raw compiler-image certificate, and verify the additional
    private direction and the group budget on the actual output of the prepass. -/
namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupMass.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable deny)
open AffineRelativeBasis (holds_append)
open AffineObservationRank (homogeneous)
open AffineObservationRank.Conditioned.Shared.Absorbed (Job validate)
open AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection
  (traceBoard Varies removable removable_exact mem_without mem_step step_sublist iterate_sublist iterate_board)
open AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass
  (charge bill homogeneous_select_length homogeneous_deny clear_of_global_bill directions eligible dropGroup)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateDirection.Replay
  (ternary_geometry ternary_certificate ternary_retains_triangle ternary_still_open)

open private ternary ternaryTable ternaryJobs ternaryGuards ternary_positive triangle
  denial makeQuery validGuard remaining checkedTrace checkedTrace_exact guard_proves_nonaffine
  from ReplayObservationRankPrivateDirection1788
open private trace_realized from ResidualAffineObservationRankPrivateDirectionBoundary

set_option maxHeartbeats 2800000
set_option maxRecDepth 19000

private def raw : Query := SharedStack.query ternary
private def linear : Query := RankOneClosure.close raw
private def pre : Query := AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.prepare raw
private def fourth : Clause Nat := denial [21,2,23]
private def allGuards : CNF Nat := remaining ternaryTable ternaryGuards

private theorem raw_eq : raw = makeQuery ternaryTable := ternary_geometry

attribute [local irreducible] SharedStack.query RankOneClosure.close in
private theorem original_upper : linear.2 ⊆ allGuards :=
  (congrArg (fun q : Query => (RankOneClosure.close q).2 ⊆ allGuards) raw_eq).mpr
    (checkedTrace_exact ternary_certificate).1

private theorem ambientStable :
    RankOneClosure.Stable (makeQuery ternaryTable) (traceBoard (makeQuery ternaryTable) ternaryJobs) := by
  have checked := ternary_certificate
  simp only [checkedTrace,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at checked
  obtain ⟨⟨valid,total⟩,controls⟩ := checked
  constructor
  · exact fun a ha => ((holds_append ..).mp ha).1
  · intro c hc law a ha
    rcases total c hc with openRow | recorded
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp openRow
      exact (guard_proves_nonaffine (controls g hg) law).elim
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp recorded
      obtain ⟨base,pins⟩ := (holds_append ..).mp ha
      exact trace_realized valid base (fun _ h => (List.not_mem_nil h).elim) pins j hj

attribute [local irreducible] SharedStack.query RankOneClosure.close in
private theorem boardTransfer :
    RankOneClosure.Entails (traceBoard (makeQuery ternaryTable) ternaryJobs) linear.1 :=
  (congrArg (fun q : Query => RankOneClosure.Entails
    (traceBoard (makeQuery ternaryTable) ternaryJobs) (RankOneClosure.close q).1) raw_eq).mpr
    (RankOneClosure.stable_entails_close ambientStable)

private def firstModel : Assignment :=
  ([1,6,11,20,21,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,150,158,165,173,182,183,191,200] :
    List Nat).contains

private def thirdModel : Assignment :=
  ([1,6,11,20,23,24,29,36,44,51,59,68,69,77,86,94,101,116,125,126,134,143,151,158,173,182,183,191,200] :
    List Nat).contains

private theorem split_guards : allGuards = triangle.2 ++ [fourth] := by
  have test : (allGuards == triangle.2 ++ [fourth]) = true := by decide +kernel
  exact beq_iff_eq.mp test

attribute [local irreducible] SharedStack.query RankOneClosure.close in
theorem fourth_removable (used : fourth ∈ linear.2) : removable linear fourth = true := by
  have checked : AffineRows.test (traceBoard (makeQuery ternaryTable) ternaryJobs) firstModel = true ∧
      AffineRows.test (traceBoard (makeQuery ternaryTable) ternaryJobs) thirdModel = true := by
    decide +kernel
  have first := boardTransfer _ ((AffineRows.test_exact ..).mp checked.1)
  have third := boardTransfer _ ((AffineRows.test_exact ..).mp checked.2)
  have copies (r : Clause Nat) (hr : r ∈ linear.2) (ne : r ≠ fourth) : r ∈ triangle.2 := by
    have someRow := original_upper hr
    rw [split_guards,List.mem_append] at someRow
    exact someRow.elim id (fun this => (ne (List.mem_singleton.mp this)).elim)
  have agree (v : Nat) (hv : v ∈ triangle.2.distinctVars) : firstModel v = thirdModel v := by
    have test : (triangle.2.distinctVars.all fun x => firstModel x == thirdModel x) = true :=
      by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp test v hv)
  have visible : 21 ∈ linear.2.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨fourth,used,false,List.mem_cons_self⟩)
  refine (removable_exact (q := linear) ⟨firstModel,first⟩ fourth).mpr
    ⟨firstModel,thirdModel,first,third,?_,21,visible,by decide +kernel⟩
  intro v hv
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  have hh := mem_without.mp hc
  exact agree v (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,copies c hh.1 hh.2,b,hl⟩))

attribute [local irreducible] SharedStack.query RankOneClosure.close in
theorem prepared_subset_triangle : pre.2 ⊆ triangle.2 := by
  let s := AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.step
  have first : (s linear).2 ⊆ triangle.2 := by
    intro c hc
    obtain ⟨onRows,kept⟩ := mem_step.mp hc
    have row := original_upper onRows
    rw [split_guards,List.mem_append] at row
    rcases row with inside | extra
    · exact inside
    · obtain rfl := List.mem_singleton.mp extra
      exact (Bool.false_ne_true (kept.symm.trans (fourth_removable onRows))).elim
  intro c hc
  change c ∈ (s^[linear.2.length] linear).2 at hc
  cases count : linear.2.length with
  | zero =>
    have empty := List.length_eq_zero_iff.mp count
    exact (List.not_mem_nil (empty ▸ (iterate_sublist linear linear.2.length).subset hc)).elim
  | succ n =>
    rw [count,Function.iterate_succ_apply] at hc
    exact first ((iterate_sublist (s linear) n).subset hc)

theorem prepared_triangle_exact : ∀ c, c ∈ pre.2 ↔ c ∈ triangle.2 :=
  fun _ => ⟨fun h => prepared_subset_triangle h,fun h => ternary_retains_triangle h⟩

private theorem bill_le (H : AffineRows.Equations) (f : CNF Nat)
    (each : ∀ c ∈ f, charge 3 H c ≤ 2) :
    bill 3 H f ≤ 2 * f.length := by
  induction f with
  | nil => simp [bill]
  | cons c cs ih =>
    have head := each c List.mem_cons_self
    have tail := ih (fun r hr => each r (List.mem_cons_of_mem _ hr))
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

attribute [local irreducible] SharedStack.query RankOneClosure.close in
theorem raw_bill_at_most_six : bill 3 (homogeneous pre.1) pre.2.dedup ≤ 6 := by
  have size : pre.2.dedup.length ≤ 3 := by
    have subset : pre.2.dedup ⊆ triangle.2 :=
      fun c hc => prepared_subset_triangle (List.mem_dedup.mp hc)
    exact (List.nodup_dedup _).length_le_of_subset subset
  have board : pre.1 = linear.1 := iterate_board linear linear.2.length
  have each (c : Clause Nat) (hc : c ∈ pre.2.dedup) : charge 3 (homogeneous pre.1) c ≤ 2 := by
    have old : c ∈ linear.2 := (iterate_sublist linear linear.2.length).subset (List.mem_dedup.mp hc)
    have present : c ∈ (RankOneClosure.close raw).2 := old
    obtain ⟨live,rank⟩ := RankOneClosure.close_residual_rank raw present
    have same := homogeneous_select_length live
    rw [homogeneous_deny] at same
    have low : 3 - (AffineRelativeBasis.select (homogeneous linear.1)
      (AffineTriangularPivots.cold (c.map Prod.fst))).length ≤ 1 := by
      rw [show linear.1 = (RankOneClosure.close raw).1 from rfl,same]
      omega
    rw [board,charge]
    exact Nat.pow_le_pow_right (by decide) low
  exact (bill_le _ _ each).trans (by omega)

attribute [local irreducible] SharedStack.query RankOneClosure.close in
theorem raw_ternary_clears :
    (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass.prepare 0 raw).2 = [] := by
  have fits (c : Clause Nat) (hc : c ∈ pre.2) : c.length ≤ 3 := by
    have check : triangle.2.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check c (prepared_subset_triangle hc))
  exact clear_of_global_bill (cap := 0) fits (raw_bill_at_most_six.trans_lt (by decide))

attribute [local irreducible] SharedStack.query in
theorem raw_ternary_recovers :
    PrivateDirection.solve 0 0 ternary = none ∧ solve 0 0 0 ternary = some true := by
  refine ⟨ternary_still_open,?_⟩
  exact AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass.solve_of_cleared
    (q := raw) raw_ternary_clears ((SharedStack.query_exact ternary).mpr ternary_positive)

private def cover : Query := ([],[
  [(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,true)],[(0,false),(1,false)]])

theorem equality_can_cover : bill 3 (directions cover.1 []) cover.2 = 8 ∧
    eligible 3 cover cover.2 = false ∧ ¬ Satisfiable cover := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨a,_,yes⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;>
    simp [cover,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1] at yes

private def anchored : Query := ([],[[(0,false),(1,false)],[(0,true)],[(1,true)]])
private def deniedPair : CNF Nat := [[(0,false),(1,false)]]

theorem ignoring_exterior_is_unsound :
    bill 3 (directions anchored.1 []) deniedPair = 2 ∧
    eligible 3 anchored deniedPair = false ∧
    Satisfiable (dropGroup anchored deniedPair) ∧ ¬ Satisfiable anchored := by
  refine ⟨by decide +kernel,by decide +kernel,⟨fun _ => true,by simp [anchored,dropGroup,AffineSystem.Holds],rfl⟩,?_⟩
  rintro ⟨a,_,yes⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;>
    simp [anchored,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1] at yes

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupMass.Replay

