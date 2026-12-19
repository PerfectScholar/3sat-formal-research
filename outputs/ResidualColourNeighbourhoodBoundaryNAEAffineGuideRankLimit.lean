import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankLower
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch

open Cslib.Logic.PL Cslib.Complexity
open RetainedBoundary (merge)
open TwoTerminal (localRows mem_local)

set_option maxRecDepth 22300
set_option maxHeartbeats 5700000

private theorem slot_rows {n i : Nat} (hi : i < n) : triple i ∈ linked n ∧ tie i ∈ linked n :=
  ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩,
   List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩⟩

private theorem tie_mix_exact (i : Nat) (a : Assignment) :
    Mix a (tie i) ↔ a (leftName i) = a (rightName i) := by
  cases l : a (leftName i) <;> cases r : a (rightName i) <;>
    simp [tie,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,l,r]

private theorem all_equal_not_mixed (a : Assignment) (i : Nat)
    (l : a (leftName i) = a 0) (r : a (rightName i) = a 0) : ¬ Mix a (triple i) := by
  cases b : a 0 <;> simp [triple,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,b,l,r]

theorem neutral_linked_full {n : Nat} {h : List Nat} (neutral : PrefixAutarky.Neutral (linked n) h)
    (hit : ∃ x ∈ (linked n).vars, x ∈ h) :
    (linked n).vars ⊆ h := by
  classical
  obtain ⟨a,model⟩ := neutral
  have linkedTie (i : Nat) (hi : i < n) (touch : leftName i ∈ h ∨ rightName i ∈ h)
      (b : Assignment) : merge h b a (leftName i) = merge h b a (rightName i) := by
    have row : tie i ∈ localRows (linked n) h := by
      obtain l | r := touch
      · exact mem_local.mpr ⟨(slot_rows hi).2,(leftName i,true),by simp [tie],l⟩
      · exact mem_local.mpr ⟨(slot_rows hi).2,(rightName i,false),by simp [tie],r⟩
    exact (tie_mix_exact ..).mp ((models_iff ..).mp (model b) _ row)
  have both (i : Nat) (hi : i < n) (touch : leftName i ∈ h ∨ rightName i ∈ h) :
      leftName i ∈ h ∧ rightName i ∈ h := by
    rcases touch with l | r
    · refine ⟨l,?_⟩
      by_contra nr
      have equal := linkedTie i hi (.inl l) (fun _ => !(a (leftName i)))
      cases a (leftName i) <;> simp_all [merge]
    · refine ⟨?_,r⟩
      by_contra nl
      have equal := linkedTie i hi (.inr r) (fun _ => !(a (rightName i)))
      cases a (rightName i) <;> simp_all [merge]
  have impliesRoot (i : Nat) (hi : i < n) (touch : leftName i ∈ h ∨ rightName i ∈ h) :
      0 ∈ h := by
    obtain ⟨l,r⟩ := both i hi touch
    by_contra off
    let b : Assignment := fun _ => a (leftName i)
    have row : triple i ∈ localRows (linked n) h :=
      mem_local.mpr ⟨(slot_rows hi).1,(leftName i,true),by simp [triple],l⟩
    have mix := (models_iff ..).mp (model b) _ row
    have z : merge h b a 0 = a (leftName i) := by simp [merge,off,b]
    have aL : merge h b a (leftName i) = a (leftName i) := by simp [merge,l]
    exact all_equal_not_mixed _ i (aL.trans z.symm)
      ((linkedTie i hi (.inl l) b).symm.trans (aL.trans z.symm)) mix
  have root : 0 ∈ h := by
    obtain ⟨x,live,inside⟩ := hit
    obtain ⟨r,used,s,atRow⟩ := CNF.mem_vars.mp live
    obtain ⟨i,index,localRow⟩ := List.mem_flatMap.mp used
    have hi := List.mem_range.mp index
    have names := List.mem_map_of_mem (f := Prod.fst) atRow
    simp only [List.mem_cons,List.not_mem_nil,or_false] at localRow
    rcases localRow with rfl | rfl
    · simp only [triple,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at names
      rcases names with rfl | rfl | rfl
      · exact impliesRoot i hi (.inl inside)
      · exact impliesRoot i hi (.inr inside)
      · exact inside
    · simp only [tie,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at names
      rcases names with rfl | rfl
      · exact impliesRoot i hi (.inl inside)
      · exact impliesRoot i hi (.inr inside)
  have all (i : Nat) (hi : i < n) : leftName i ∈ h ∧ rightName i ∈ h := by
    apply both i hi
    by_contra! outside
    let b : Assignment := fun _ => a 0
    have row : triple i ∈ localRows (linked n) h :=
      mem_local.mpr ⟨(slot_rows hi).1,(0,true),by simp [triple],root⟩
    have mix := (models_iff ..).mp (model b) _ row
    apply all_equal_not_mixed (merge h b a) i _ _ mix
    · simp [merge,root,outside.1,b]
    · simp [merge,root,outside.2,b]
  intro x live
  obtain ⟨r,used,s,atRow⟩ := CNF.mem_vars.mp live
  obtain ⟨i,index,localRow⟩ := List.mem_flatMap.mp used
  have sides := all i (List.mem_range.mp index)
  have names := List.mem_map_of_mem (f := Prod.fst) atRow
  simp only [List.mem_cons,List.not_mem_nil,or_false] at localRow
  rcases localRow with rfl | rfl
  · simp only [triple,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at names
    rcases names with rfl | rfl | rfl
    · exact sides.1
    · exact sides.2
    · exact root
  · simp only [tie,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at names
    rcases names with rfl | rfl
    · exact sides.1
    · exact sides.2

private theorem full_body {n : Nat} {h : List Nat} (all : (linked n).vars ⊆ h) :
    localBody (linked n) h = linked n := by
  have live (r : Row) (src : r ∈ linked n) (l : Lit) (inRow : l ∈ r) : l.1 ∈ h :=
    all (CNF.mem_vars.mpr ⟨r,src,l.2,l.eta ▸ inRow⟩)
  have selected : localRows (linked n) h = linked n := by
    apply List.filter_eq_self.mpr
    intro r src
    obtain ⟨i,_,listed⟩ := List.mem_flatMap.mp src
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · exact PrefixAutarky.touches_iff.mpr ⟨(0,true),by simp [triple],live _ src _ (by simp [triple])⟩
    · exact PrefixAutarky.touches_iff.mpr
        ⟨(leftName i,true),by simp [tie],live _ src _ (by simp [tie])⟩
  unfold localBody
  rw [selected]
  calc
    (linked n).map (GuidedAutarky.project h) = (linked n).map id := by
      apply List.map_congr_left
      intro r src
      exact List.filter_eq_self.mpr (fun l hl => List.contains_iff_mem.mpr (live r src l hl))
    _ = linked n := List.map_id _

/-- Below the required number of equations the regional preprocessor cannot
    delete a row, even if the catalogue tries an arbitrary private scope. -/
theorem linked_reduce_stuck {n k : Nat} (small : k < n) : reduce k (linked n) = linked n := by
  apply List.filter_eq_self.mpr
  intro r listed
  by_cases hit : TwoTerminal.touches (mask k (linked n)) r = true
  · obtain ⟨l,inside,inMask⟩ := PrefixAutarky.touches_iff.mp hit
    obtain ⟨h,accepted,hasL⟩ := List.mem_flatten.mp inMask
    have pass := (List.mem_filter.mp accepted).2
    have all := neutral_linked_full (accepts_neutral pass)
      ⟨l.1,CNF.mem_vars.mpr ⟨r,listed,l.2,l.eta ▸ inside⟩,hasL⟩
    have solved : accepts k (linked n) = true := by simpa [acceptsScope,full_body all] using pass
    exact (Nat.not_le_of_lt small ((linked_budget_exact n k).mp solved)).elim
  · simpa using hit

#print axioms neutral_linked_full
#print axioms linked_reduce_stuck

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch
