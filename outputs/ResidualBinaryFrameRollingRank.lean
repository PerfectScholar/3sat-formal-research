import ResidualBinaryFrameRollingExamples

/-! The early-zero family has unbounded relative affine rank even after private projection. -/
namespace CanonicalResidual.BinaryFrameMonomials.Rolling.Examples

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineFrameConsequences (hull hull_iff)
open AffineRelativeBasis (Presents select select_minimal solveRank solveRank_domain holds_append)

private theorem pad_true (k : Nat) (a : Assignment) : (pad k).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
  cases h : a v <;> simp [Clause.eval_cons,Literal.eval,h]

theorem hull_trivial (k : Nat) (a : Assignment) : (hull (family k).2).Holds a := by
  intro e he
  have forced := ((hull_iff (family_width k) e).mp he).2.2
  apply (AffineFrameFeedback.Examples.no_nontrivial_affine_summary (f := cross) (fun _ h => h) e).mp ?_ a
  intro x model
  apply forced
  change (cross ++ pad (k+2)).eval x = true
  simp [CNF.eval_append,model,pad_true]

private def omitGroup (i : Nat) (v : Nat) : Bool := decide (v%3 = 0 ∧ v/3 ≠ i)

theorem group_except (i j : Nat) : (group j).Holds (omitGroup i) ↔ j ≠ i := by
  have a : (3*j)%3 = 0 := by omega
  have b : (3*j)/3 = j := by omega
  simp [group,omitGroup,AffineEquation.Holds,a,b,Bool.add_eq_xor,Bool.zero_eq_false]

private theorem all_before (k : Nat) : (board k).Holds (omitGroup k) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact (group_except k i).mpr (ne_of_lt (List.mem_range.mp hi))

theorem affine_live (k : Nat) : XORSAT.Satisfiable (board k) :=
  ⟨omitGroup k,all_before k⟩

theorem select_board (k : Nat) : select [] (board k) = (board k).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have next : board (k+1) = board k ++ [group k] := by simp [board,List.range_succ]
    have rejects : AffineWidthTwo.implies ((board k).reverse,group k) = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      have model : AffineSystem.Holds (board k).reverse (omitGroup k) := by
        intro r hr
        have hit : r ∈ board k := by simpa using hr
        exact all_before k r hit
      have counter : ¬ (group k).Holds (omitGroup k) := fun same => (group_except k k).mp same rfl
      exact counter ((AffineWidthTwo.implies_exact _ _).mp all _ model)
    rw [next,List.reverse_append]
    unfold select
    rw [List.foldl_append]
    change ([group k].foldl (AffineRelativeBasis.step []) (select [] (board k))) =
      [group k].reverse ++ (board k).reverse
    rw [ih]
    simp [AffineRelativeBasis.step,rejects]

private theorem no_private (k : Nat) : AffineAbsorption.hidden (family k,[]) = [] := by
  unfold AffineAbsorption.hidden
  apply List.filter_eq_nil_iff.mpr
  intro v hv
  obtain ⟨e,he,where_⟩ := XORSAT.mem_labels.mp hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have bound : v < 3*(k+2) := by
    have h := List.mem_range.mp hi
    simp [group] at where_
    omega
  have seen : v ∈ (family k).2.vars :=
    CNF.mem_vars.mpr ⟨[(v,false),(v,true)],List.mem_append_right _ (List.mem_map_of_mem
      (f := fun v => [(v,false),(v,true)]) (List.mem_range.mpr bound)),false,by simp⟩
  simp [seen]

theorem projected_exact (k : Nat) (a : Assignment) :
    (AffineRelativeBasis.project (family k)).1.Holds a ↔ (board (k+2)).Holds a := by
  change (AffineRows.project (board (k+2)) (AffineAbsorption.hidden (family k,[]))).Holds a ↔ _
  rw [no_private,AffineRows.project_exact]
  constructor
  · rintro ⟨b,agrees,model⟩
    have equal : b = a := funext fun v => agrees v (by simp)
    exact equal ▸ model
  · intro model
    exact ⟨a,fun _ _ => rfl,model⟩

theorem rank_obstruction (k cap : Nat) (small : cap < k+2) : solveRank cap (family k) = none := by
  have impossible : ¬ (solveRank cap (family k)).isSome = true := by
    intro h
    rcases ((solveRank_domain cap (family k)).mp h).2 with dead | ⟨chosen,fit,presents⟩
    · obtain ⟨a,model⟩ := affine_live (k+2)
      exact dead ⟨a,(holds_append _ _ _).mpr ⟨(projected_exact k a).mpr model,hull_trivial k a⟩⟩
    · have live : XORSAT.Satisfiable (board (k+2) ++ []) := by simpa using affine_live (k+2)
      have equiv : Presents [] (board (k+2)) chosen := fun a _ =>
        (presents a (hull_trivial k a)).trans (projected_exact k a)
      have min := (select_minimal [] (board (k+2)) chosen live equiv).trans fit
      rw [select_board] at min
      simp [board] at min
      omega
  cases h : solveRank cap (family k) <;> simp_all

end CanonicalResidual.BinaryFrameMonomials.Rolling.Examples
