import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityConfluence
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

open SignedSharing (Triple)
open Ports.Closure (cleaned quotient coalesce tautology)
open Wires.RoleExpansion (tag transform lifted gadget block expanded tether)

theorem role_copy_contracts {q : Query} {r : Triple} (used : r ∈ q.1) {j x : Nat}
    (place : (j = 0 ∧ x = r.1) ∨ (j = 1 ∧ x = r.2.1) ∨ (j = 2 ∧ x = r.2.2))
    {out : Query} {ρ : Nat → Nat} (reduced : Reduction (transform q) out ρ) (stop : select out = none) :
    ρ (tag (j+1) x) = ρ (tag 0 x) :=
  reduced.normal_recognizes stop (role_gadget_recognized used place).1

theorem role_row_copies_contract {q : Query} {r : Triple} (used : r ∈ q.1)
    {out : Query} {ρ : Nat → Nat} (reduced : Reduction (transform q) out ρ) (stop : select out = none) :
    ρ (tag 1 r.1) = ρ (tag 0 r.1) ∧ ρ (tag 2 r.2.1) = ρ (tag 0 r.2.1) ∧
      ρ (tag 3 r.2.2) = ρ (tag 0 r.2.2) :=
  ⟨role_copy_contracts used (j := 0) (x := r.1) (Or.inl ⟨rfl,rfl⟩) reduced stop,
    role_copy_contracts used (j := 1) (x := r.2.1) (Or.inr (Or.inl ⟨rfl,rfl⟩)) reduced stop,
    role_copy_contracts used (j := 2) (x := r.2.2) (Or.inr (Or.inr ⟨rfl,rfl⟩)) reduced stop⟩


theorem role_core_contracts (q : Query) :
    ∃ ρ,Reduction (transform q) (core (transform q)) ρ ∧
      ∀ r ∈ q.1,ρ (tag 1 r.1) = ρ (tag 0 r.1) ∧
        ρ (tag 2 r.2.1) = ρ (tag 0 r.2.1) ∧ ρ (tag 3 r.2.2) = ρ (tag 0 r.2.2) := by
  obtain ⟨ρ,reduced⟩ := core_reduces (transform q)
  have fixed := core_fixed (transform q)
  exact ⟨ρ,reduced,fun _ used => role_row_copies_contract used reduced fixed⟩

theorem role_lifted_row_relabelled {q : Query} {r : Triple} (used : r ∈ q.1)
    {out : Query} {ρ : Nat → Nat} (reduced : Reduction (transform q) out ρ) (stop : select out = none) :
    Pivot.rename ρ (Wires.RoleExpansion.lifted r) = Pivot.rename (ρ ∘ tag 0) r := by
  obtain ⟨a,b,c⟩ := role_row_copies_contract used reduced stop
  simp [Pivot.rename,Wires.RoleExpansion.lifted,a,b,c]

theorem role_reciprocal_rows_removed {q : Query} {r : Triple} (used : r ∈ q.1) {j x : Nat}
    (place : (j = 0 ∧ x = r.1) ∨ (j = 1 ∧ x = r.2.1) ∨ (j = 2 ∧ x = r.2.2))
    {out : Query} {ρ : Nat → Nat} (reduced : Reduction (transform q) out ρ) (stop : select out = none) :
    Pivot.rename ρ (tag 0 x,tag (j+1) x,tag (j+4) x) ∉ out.1 ∧
      Pivot.rename ρ (tag (j+1) x,tag 0 x,tag (j+7) x) ∉ out.1 := by
  have merged := role_copy_contracts used place reduced stop
  have noneTaut {t : Triple} (trivial : tautology t = true) : t ∉ out.1 := by
    rw [← fixed_cleaned stop]
    intro used
    have good := (List.mem_filter.mp used).2
    simp [trivial] at good
  constructor
  · apply noneTaut
    exact (tautology_exact ..).mpr (Or.inl merged.symm)
  · apply noneTaut
    exact (tautology_exact ..).mpr (Or.inl merged)

private theorem cleaned_append (a b : SignedSharing.Form) : cleaned (a ++ b) = cleaned a ++ cleaned b := by
  simp [cleaned]

private theorem cleaned_gadget_length {ρ : Nat → Nat} {j x : Nat} (same : ρ (tag (j+1) x) = ρ (tag 0 x)) :
    (cleaned ((Wires.RoleExpansion.gadget j x).map (Pivot.rename ρ))).length ≤ 1 := by
  have first : tautology (Pivot.rename ρ (tag 0 x,tag (j+1) x,tag (j+4) x)) = true :=
    (tautology_exact ..).mpr (Or.inl same.symm)
  have second : tautology (Pivot.rename ρ (tag (j+1) x,tag 0 x,tag (j+7) x)) = true :=
    (tautology_exact ..).mpr (Or.inl same)
  have drop :
      cleaned ((Wires.RoleExpansion.gadget j x).map (Pivot.rename ρ)) =
        cleaned [Pivot.rename ρ (tag (j+4) x,tag (j+1) x,tag (j+7) x)] := by
    simp [Wires.RoleExpansion.gadget,Wires.threeRows,cleaned,first,second]
  rw [drop]
  exact (Ports.Closure.cleaned_sublist _).length_le

private theorem role_block_length {q : Query} {r : Triple} (used : r ∈ q.1)
    {out : Query} {ρ : Nat → Nat} (reduced : Reduction (transform q) out ρ) (stop : select out = none) :
    (cleaned ((Wires.RoleExpansion.block r).map (Pivot.rename ρ))).length ≤ 4 := by
  obtain ⟨eq₁,eq₂,eq₃⟩ := role_row_copies_contract used reduced stop
  have a := cleaned_gadget_length (j := 0) (x := r.1) eq₁
  have b := cleaned_gadget_length (j := 1) (x := r.2.1) eq₂
  have c := cleaned_gadget_length (j := 2) (x := r.2.2) eq₃
  change (cleaned (([lifted r] ++ (gadget 0 r.1 ++ gadget 1 r.2.1 ++ gadget 2 r.2.2)).map
    (Pivot.rename ρ))).length ≤ 4
  simp only [List.map_append,cleaned_append,List.length_append]
  have one := (Ports.Closure.cleaned_sublist ([lifted r].map (Pivot.rename ρ))).length_le
  simp only [List.length_map,List.length_singleton] at one
  omega

theorem role_normal_row_bound {q out : Query} {ρ : Nat → Nat} (reduced : Reduction (transform q) out ρ)
    (stop : select out = none) : out.1.length ≤ 34*q.1.length+1 := by
  have mappedBound (f : SignedSharing.Form) (inside : f ⊆ q.1) :
      (cleaned ((expanded f).map (Pivot.rename ρ))).length ≤ 4*f.length := by
    induction f with
    | nil => simp [expanded,cleaned]
    | cons r rs ih =>
      have head := role_block_length (inside List.mem_cons_self) reduced stop
      have tail := ih (fun _ h => inside (List.mem_cons_of_mem _ h))
      change (cleaned ((block r ++ expanded rs).map (Pivot.rename ρ))).length ≤ 4*(rs.length+1)
      simp only [List.map_append,cleaned_append,List.length_append]
      omega
  have expandedCount (f : SignedSharing.Form) : (expanded f).length = 10*f.length := by
    induction f with
    | nil => rfl
    | cons r rs ih =>
      change (block r ++ expanded rs).length = 10*(rs.length+1)
      rw [List.length_append,ih]
      simp [block,gadget,Wires.threeRows]
      omega
  rw [reduced.normal_rows stop]
  let f := expanded q.1
  let leaves := (Pivot.names f).map tether
  have count := Wires.RoleExpansion.transform_row_count q
  change (tether 12 :: (f ++ leaves)).length = 40*q.1.length+1 at count
  simp only [List.length_cons,List.length_append] at count
  have base : f.length = 10*q.1.length := expandedCount q.1
  have leafCount : leaves.length = 30*q.1.length := by omega
  change (cleaned (([tether 12] ++ (f ++ leaves)).map (Pivot.rename ρ))).length ≤ 34*q.1.length+1
  simp only [List.map_append,cleaned_append,List.length_append]
  have one := (Ports.Closure.cleaned_sublist ([tether 12].map (Pivot.rename ρ))).length_le
  simp only [List.length_map,List.length_singleton] at one
  have trees := (Ports.Closure.cleaned_sublist (leaves.map (Pivot.rename ρ))).length_le
  simp only [List.length_map,leafCount] at trees
  have body : (cleaned (f.map (Pivot.rename ρ))).length ≤ 4*q.1.length := mappedBound q.1 (fun _ h => h)
  omega

theorem role_core_row_bound (q : Query) : (core (transform q)).1.length ≤ 34*q.1.length+1 := by
  obtain ⟨_,reduced⟩ := core_reduces (transform q)
  exact role_normal_row_bound reduced (core_fixed _)


def orderExample : Query := ([(4,2,1),(2,4,1),(2,0,3),(0,2,3)],4,0)

theorem order_example_agrees :
    core (quotient orderExample (4,2)) = core (quotient orderExample (2,0)) := by
  have first : recognizes orderExample.1 4 2 = true :=
    recognizes_wire (r := (4,2,1)) (s := (2,4,1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have second : recognizes orderExample.1 2 0 = true :=
    recognizes_wire (r := (2,0,3)) (s := (0,2,3)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (core_after_reduction (reduction_quotient first)).trans
    (core_after_reduction (reduction_quotient second)).symm

set_option maxHeartbeats 3500000 in
theorem order_example_result :
    core (quotient orderExample (4,2)) = ([],0,0) ∧ core (quotient orderExample (2,0)) = ([],0,0) := by
  have left : core (quotient orderExample (4,2)) = ([],0,0) := by decide +kernel
  exact ⟨left,order_example_agrees.symm.trans left⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
