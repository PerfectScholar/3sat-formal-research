import ResidualPhaseRelativeBorderPortChainExchangeBranchSearch
import ResidualPhaseRelativeBorderPortChainParityLiftExamples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open ParityLift (equalityRegion equality_table_rows)

private theorem covered_occurrences (f : Tables) (names : List Nat)
    (cover : ∀ c∈f, ∃ v∈c.scope, v∈names) :
    f.length≤(f.vars.filter (fun v => names.contains v)).length := by
  induction f with
  | nil => simp [CSP.vars]
  | cons c tail ih =>
    have tailCover := ih (fun d hd => cover d (List.mem_cons_of_mem _ hd))
    obtain ⟨v,used,name⟩ := cover c List.mem_cons_self
    have member : v∈c.scope.filter (fun v => names.contains v) :=
      List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr name⟩
    have first := List.length_pos_of_mem member
    change tail.length+1≤((c.scope++CSP.vars tail).filter (fun v => names.contains v)).length
    rw [List.filter_append,List.length_append]
    omega

theorem cover_lower (f : Tables) (names : List Nat) (cap : ∀ v, f.vars.count v≤2)
    (cover : ∀ c∈bad f, ∃ v∈c.scope, v∈names) : (bad f).length≤2*names.length := by
  let matching := (bad f).vars.filter (fun v => names.contains v)
  have inVars : List.Sublist matching f.vars :=
    List.filter_sublist.trans (List.filter_sublist.flatMap Constraint.scope)
  have subset : matching.dedup.toFinset ⊆ names.toFinset := by
    intro v present
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp
      (List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp present))).2)
  have count : matching.dedup.length≤names.length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact (Finset.card_le_card subset).trans (List.toFinset_card_le _)
  calc
    (bad f).length ≤ matching.length := covered_occurrences _ _ cover
    _ = (matching.dedup.map fun v => matching.count v).sum :=
      (List.sum_map_count_dedup_eq_length matching).symm
    _ ≤ (matching.dedup.map fun _ => 2).sum :=
      List.sum_le_sum fun v _ => (inVars.count_le v).trans (cap v)
    _ = 2*matching.dedup.length := by simp [Nat.mul_comm]
    _ ≤ 2*names.length := Nat.mul_le_mul_left 2 count

def repeatedEquality : Network := [equalityRegion,equalityRegion]

private def equality : Constraint Table Nat :=
  ⟨⟨3,[[false,false,false],[true,true,true]]⟩,[0,1,2]⟩

theorem different_scopes_share_choice :
    let f := ParityLift.lift [equality,⟨equality.rel,[0,3,4]⟩]
    selected f=[0] ∧ (bad f).length=2 := by decide

private theorem equalityTables : tables repeatedEquality=[equality,equality] := by
  simp only [tables,repeatedEquality,List.map_cons,List.map_nil,equality_table_rows,equality]

theorem shared_cover :
    (prepare repeatedEquality).2=[0] ∧ (bad (prepare repeatedEquality).1).length=2 := by
  rw [prepare,equalityTables]
  decide

private theorem equalityBudget : within (prepare repeatedEquality)=true := by
  rw [prepare,equalityTables]
  decide

theorem shared_branch_count : (enumList (searchWidth (prepare repeatedEquality))).length=2 := by
  rw [(branch_count _ equalityBudget).1,shared_cover.1]
  decide

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
