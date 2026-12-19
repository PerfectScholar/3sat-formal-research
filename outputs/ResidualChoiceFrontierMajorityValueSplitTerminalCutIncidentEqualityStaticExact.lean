import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityStaticCalculus

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static

open SignedSharing (Form Triple Source rowHolds)
open Ports.Closure (cleaned tautology equalityRow cleanStep)

private theorem class_nonempty (f : Form) (x : Nat) : ∃ m, Derives f (.equal x m) :=
  ⟨x,.reflexive x⟩

noncomputable def representative (f : Form) (x : Nat) : Nat := by
  classical
  exact Nat.find (class_nonempty f x)

theorem representative_member (f : Form) (x : Nat) : Derives f (.equal x (representative f x)) := by
  classical
  exact Nat.find_spec (class_nonempty f x)

theorem representative_le {f : Form} {x y : Nat} (h : Derives f (.equal x y)) :
    representative f x ≤ y := by
  classical
  exact Nat.find_min' (class_nonempty f x) h

theorem representative_exact (f : Form) (x y : Nat) :
    representative f x = representative f y ↔ Derives f (.equal x y) := by
  constructor
  · intro eq
    have left := representative_member f x
    have right := (representative_member f y).symmetric
    rw [eq] at left
    exact left.transitive right
  · intro proof
    exact Nat.le_antisymm (representative_le (proof.transitive (representative_member f y)))
      (representative_le (proof.symmetric.transitive (representative_member f x)))

theorem representative_idempotent (f : Form) (x : Nat) :
    representative f (representative f x) = representative f x :=
  ((representative_exact ..).mpr (representative_member f x)).symm

noncomputable def normalize (q : Query) : Query :=
  let ρ := representative q.1
  (cleaned (q.1.map (Pivot.rename ρ)),ρ q.2.1,ρ q.2.2)

theorem normalize_reduces (q : Query) : Reduction q (normalize q) (representative q.1) := by
  refine ⟨⟨cleaned_idempotent _,rfl⟩,fun x => representative_le (.reflexive x),?_⟩
  intro out σ fixed projected x
  exact ((representative_member q.1 x).projected projected fixed).symm

private theorem normalize_row {q : Query} {r : Triple} (used : r ∈ (normalize q).1) :
    ∃ t ∈ q.1, Pivot.rename (representative q.1) t = r ∧ tautology r = false := by
  obtain ⟨hit,keep⟩ := List.mem_filter.mp used
  obtain ⟨t,listed,same⟩ := List.mem_map.mp hit
  exact ⟨t,listed,same,by simpa only [Bool.not_eq_true'] using keep⟩

theorem normalize_no_units (q : Query) : (normalize q).1.find? equalityRow = none := by
  apply List.find?_eq_none.mpr
  intro r used bad
  obtain ⟨⟨x,y,z⟩,listed,rfl,nontrivial⟩ := normalize_row (q := q) used
  let ρ := representative q.1
  have ends : ρ y = ρ z := beq_iff_eq.mp bad
  have inferred : Derives q.1 (.equal x y) :=
    Derives.unit_from_equal_ends listed ((representative_exact ..).mp ends)
  have removed : tautology (Pivot.rename ρ (x,y,z)) = true := (tautology_exact ..).mpr
    (Or.inl ((representative_exact ..).mpr inferred))
  exact Bool.noConfusion (nontrivial.symm.trans removed)

theorem normalize_already_clean (q : Query) : cleaned (normalize q).1 = (normalize q).1 :=
  cleaned_idempotent _

private theorem normalize_name_fixed {q : Query} {p : Nat} (used : p ∈ Pivot.names (normalize q).1) :
    representative q.1 p = p := by
  obtain ⟨r,listed,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨⟨x,y,z⟩,_,rfl,_⟩ := normalize_row (q := q) listed
  simp only [Pivot.rowNames,Pivot.rename,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl <;> apply representative_idempotent

theorem normalize_no_equalities {q : Query} {p t : Nat}
    (used : p ∈ Pivot.names (normalize q).1) (target : t ∈ targets (normalize q).1 p) (apart : p ≠ t) :
    recognizes (normalize q).1 p t = false := by
  let ρ := representative q.1
  have pFixed : ρ p = p := normalize_name_fixed used
  obtain ⟨r,listed,_,still⟩ := target_in_row target
  have tFixed : ρ t = t := normalize_name_fixed (List.mem_flatMap.mpr ⟨r,listed,still⟩)
  have no : ¬ Derives q.1 (.equal p t) := by
    intro equality
    have exactLabel : ρ p = ρ t := (representative_exact ..).mpr equality
    rw [pFixed,tFixed] at exactLabel
    exact apart exactLabel
  obtain ⟨a,pFalse,tTrue,invariant,witness⟩ := Derives.neighborhood_witness no
  have model : Source (Pivot.incident (normalize q).1 p) a := by
    intro row hit
    obtain ⟨live,here⟩ := List.mem_filter.mp hit
    obtain ⟨⟨x,y,z⟩,orig,rfl,_⟩ := normalize_row (q := q) live
    have occ := (Pivot.mentions_exact ..).mp here
    change ρ x = p ∨ ρ y = p ∨ ρ z = p at occ
    have member (label : Nat) (h : ρ label = p) : Derives q.1 (.equal p label) :=
      (representative_exact ..).mp (pFixed.trans h.symm)
    have localCase := occ.imp (member x) (fun tail => tail.imp (member y) (member z))
    have holds := witness x y z orig localCase
    change a x = a y ∨ a x = a z at holds
    have across (label : Nat) : a (ρ label) = a label :=
      (invariant label (ρ label) (representative_member ..)).symm
    change a (ρ x) = a (ρ y) ∨ a (ρ x) = a (ρ z)
    simpa only [across] using holds
  apply Bool.eq_false_iff.mpr
  intro hit
  have noTrue := (recognizes_fixed ..).mp hit a model pFalse
  exact Bool.noConfusion (tTrue.symm.trans noTrue)

theorem normalize_fixed (q : Query) : IncidentEquality.select (normalize q) = none := by
  apply (IncidentEquality.select_none _).mpr
  constructor
  · simp only [cleanStep,normalize_already_clean,normalize_no_units,Nat.lt_irrefl,ite_false]
  · apply (first_none _).mpr
    exact fun _ used _ found apart => normalize_no_equalities (q := q) used found apart

theorem normalize_eq_core (q : Query) : normalize q = IncidentEquality.core q := by
  obtain ⟨_,actual⟩ := IncidentEquality.core_reduces q
  exact ((normalize_reduces q).normal_unique actual (normalize_fixed q) (IncidentEquality.core_fixed q)).2

theorem normal_form_equality_exact {q out : Query} {ρ : Nat → Nat} (reduced : Reduction q out ρ)
    (fixed : IncidentEquality.select out = none) (p t : Nat) :
    Derives q.1 (.equal p t) ↔ ρ p = ρ t := by
  have mapEq := ((normalize_reduces q).normal_unique reduced (normalize_fixed q) fixed).1
  rw [← mapEq]
  exact (representative_exact ..).symm

theorem conditional_derived {f : Form} {p u v : Nat} (rule : Relay.Witness f p u v)
    (seed : Derives f (.equal p u)) : Derives f (.equal p v) := by
  obtain ⟨m,left,right⟩ := rule
  have next : Derives f (.marked p v v) := .seed p v
  have middle : Derives f (.marked p v m) := by
    rcases right with hit | hit
    · exact .forceRight hit seed next
    · exact .forceLeft hit seed next
  rcases left with hit | hit
  · exact .rowClash hit (.reflexive p) middle next
  · exact .rowClash hit (.reflexive p) next middle

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static
