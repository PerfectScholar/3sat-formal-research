import ResidualRecursiveSeparatorGuardPairCycle

/-! A two-guard contradiction survives equivalence merging and all shallow plans. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.Clique

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)
open GuardQuotient (table merge)
open GuardQuotient.Examples (signedQuery signedFrame signed_row signed_link signed_binary guard_range)
open DepthExamples (guards triple)

def query (m : Nat) : Query := signedQuery m false false

private theorem distinct_variables {m : Nat} {r s : Clause Nat} (hr : r ∈ guards m) (hs : s ∈ guards m)
    (ne : r ≠ s) {x y : Literal Nat} (hx : x ∈ r) (hy : y ∈ s) : x.1 ≠ y.1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  have different : i ≠ j := fun eq => ne (congrArg triple eq)
  simp [triple] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega

theorem guards_conflict {m : Nat} {r s : Clause Nat} (hr : r ∈ guards m) (hs : s ∈ guards m) (ne : r ≠ s) :
    ¬ ∃ a,(query m).1.eval a = true ∧ r.eval a = true ∧ s.eval a = true := by
  rintro ⟨a,base,left,right⟩
  obtain ⟨x,hx,xYes⟩ := (Clause.eval_eq_true_iff ..).mp left
  obtain ⟨y,hy,yYes⟩ := (Clause.eval_eq_true_iff ..).mp right
  obtain ⟨u,l⟩ := x
  obtain ⟨v,k⟩ := y
  have hl : l = true := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp [triple] at hx
    tauto
  have hk : k = true := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    simp [triple] at hy
    tauto
  have edge : Cycle.deny u v ∈ (query m).1 :=
    signed_link (guard_range hr hx) (guard_range hs hy) (distinct_variables hr hs ne hx hy)
  exact (Cycle.deny_exact ..).mp ((CNF.eval_eq_true_iff ..).mp base _ edge)
    ⟨xYes.trans hl,yYes.trans hk⟩

theorem each_guard_feasible {m : Nat} {r : Clause Nat} (hr : r ∈ guards m) :
    ∃ a,(query m).1.eval a = true ∧ r.eval a = true := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  let a (v : Nat) := Decidable.decide (v = 3*i)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,(Clause.eval_eq_true_iff ..).mpr
    ⟨(3*i,true),by simp [triple],by simp [a]⟩⟩
  intro t ht
  obtain ⟨u,_,v,_,ne,rfl⟩ := signed_row ht
  apply (Cycle.deny_exact ..).mpr
  simpa [a] using (show ¬ (u = 3*i ∧ v = 3*i) from fun e => ne (e.1.trans e.2.symm))

theorem guards_inequivalent {m : Nat} {r s : Clause Nat} (hr : r ∈ guards m) (hs : s ∈ guards m)
    (ne : r ≠ s) : ¬ ∀ a,(query m).1.eval a = true → r.eval a = s.eval a := by
  intro same
  obtain ⟨a,base,yes⟩ := each_guard_feasible hr
  exact guards_conflict hr hs ne ⟨a,base,yes,(same a base).symm.trans yes⟩

theorem merge_unchanged (m : Nat) : merge (query m) = query m :=
  GuardQuotient.merge_eq_self_of_distinct (q := query m) (signed_binary m false false)
    (Cycle.guards_nodup m) (fun _ hr _ hs ne => guards_inequivalent hr hs ne)

theorem merger_refused {k m : Nat} (many : k+12 ≤ m) : GuardQuotient.decideMerged k (query m) = none := by
  have no : complete (assembled k (query m)) ≠ true :=
    GuardQuotient.Examples.signed_plan_incomplete false false many
  simp [GuardQuotient.decideMerged,merge_unchanged,decideQuery,ready,no]

theorem detects_clique {m : Nat} (many : 2 ≤ m) : refutes (query m,table (query m)) = true := by
  apply List.all_eq_true.mpr
  intro pins phase
  apply (phaseBlocked_exact (signed_binary m false false) phase).mpr
  right
  have hr : triple 0 ∈ guards m := List.mem_map_of_mem (List.mem_range.mpr (by omega))
  have hs : triple 1 ∈ guards m := List.mem_map_of_mem (List.mem_range.mpr (by omega))
  have ne : triple 0 ≠ triple 1 := by decide
  refine ⟨triple 0,hr,triple 1,hs,?_⟩
  rintro ⟨a,base,_,rYes,sYes⟩
  exact guards_conflict hr hs ne ⟨a,base,rYes,sYes⟩

theorem resolves_clique {m : Nat} (many : 2 ≤ m) : decide 0 (query m) = some false :=
  decide_of_refutes (signed_binary m false false) (detects_clique many)

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.Clique
