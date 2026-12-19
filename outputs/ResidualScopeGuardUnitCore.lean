import ResidualScopeGuardComponentNative
import ResidualPhaseRelativeBorderForcedBatchNative
import ResidualSemanticMinorityGuardNative
import ResidualScopeFormulaHullTriple

/-! Replace a guarded binary theory by its exact unit restrictions over a shared background. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardUnits

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.PinSummary.ClauseHull.Formula (unitPins eval_unitPins Fixes)

def guardedUnits (k : Clause Nat) (pins : Clause Nat) : CNF Nat := pins.map (fun l => k ++ [l])

def close (b g : CNF Nat) : Clause Nat := ForcedBatch.forced (b ++ g)

def unitContext (b : CNF Nat) (pins : Clause Nat) : CNF Nat := b ++ unitPins pins

def checkedUnits (b full : CNF Nat) (k pins : Clause Nat) : Bool × CNF Nat :=
  (SemanticMinorityGuards.equivalent (full,unitContext b pins),guardedUnits k pins)

def inspect (b g : CNF Nat) (k : Clause Nat) : Bool × CNF Nat :=
  let full := b ++ g
  if TwoSAT.solve full then
    checkedUnits b full k (ForcedBatch.forced full)
  else (true,[k])

def Binary (f : CNF Nat) : Prop := ∀ r ∈ f, (r : Clause Nat).length ≤ 2

private theorem binary_units (p : Clause Nat) : Binary (unitPins p) := by
  intro r used
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
  simp

theorem binary_append {b g : CNF Nat} (hb : Binary b) (hg : Binary g) : Binary (b++g) :=
  fun c hc => (List.mem_append.mp hc).elim (hb c) (hg c)

theorem forced_exact {f : CNF Nat} (width : Binary f) {l : Literal Nat} (live : l.1 ∈ f.distinctVars) :
    l ∈ ForcedBatch.forced f ↔ ∀ a : Nat → Bool, f.eval a = true → a l.1 = l.2 := by
  constructor
  · intro included a yes
    exact ForcedBatch.rejects_sound (ForcedBatch.mem_forced.mp included).2 yes
  · intro need
    apply ForcedBatch.mem_forced.mpr
    refine ⟨live,?_⟩
    have width' : Binary (f.restrict l.1 (!l.2)) := by
      intro c found
      obtain ⟨r,used,_,rfl⟩ := CNF.mem_restrict.mp found
      exact (List.length_filter_le ..).trans (width r used)
    have eq : HornHull.binaryPart (f.restrict l.1 (!l.2)) = f.restrict l.1 (!l.2) := by
      apply List.filter_eq_self.mpr
      intro c found
      simpa [HornHull.isBinary] using width' c found
    unfold ForcedBatch.rejects
    rw [eq,Bool.not_eq_true',Bool.eq_false_iff]
    intro yes
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp yes
    rw [CNF.eval_restrict] at model
    have impossible := need _ model
    rcases l with ⟨v,b⟩
    cases b <;> simp at impossible

private theorem units_consequence (b g : CNF Nat) (a : Nat → Bool) (all : (b++g).eval a = true) :
    (unitContext b (close b g)).eval a = true := by
  rw [unitContext,CNF.eval_append,Bool.and_eq_true,eval_unitPins]
  have facts : b.eval a = true ∧ g.eval a = true := by simpa [CNF.eval_append] using all
  exact ⟨facts.1,fun _ used => ForcedBatch.rejects_sound (ForcedBatch.mem_forced.mp used).2 all⟩

def UnitRepresentable (b g : CNF Nat) : Prop := ∃ ps : Clause Nat,
  (∀ l ∈ ps, l.1 ∈ (b++g).distinctVars) ∧ ∀ a : Nat → Bool, (b++g).eval a = (unitContext b ps).eval a

theorem inspect_exact {b g : CNF Nat} (hb : Binary b) (hg : Binary g) (k : Clause Nat) :
    (inspect b g k).1 = true ↔ ¬ (b++g).Satisfiable ∨ UnitRepresentable b g := by
  let h := b++g
  have widthFull : Binary h := binary_append hb hg
  have sat_iff : TwoSAT.solve h = true ↔ h.Satisfiable :=
    (TwoSAT.solve_eq_true_iff_mem _).trans (and_iff_right widthFull)
  by_cases sat : h.Satisfiable
  · have yes := sat_iff.mpr sat
    change (if TwoSAT.solve h then checkedUnits b h k (close b g) else (true,[k])).1 = true ↔ _
    rw [ite_eq_left yes]
    unfold checkedUnits
    constructor
    · intro tested
      have law := (SemanticMinorityGuards.equivalent_exact _).mp tested
      exact Or.inr ⟨close b g,fun _ live => (ForcedBatch.mem_forced.mp live).1,law.2.2⟩
    · rintro (no | ⟨ps,live,law⟩)
      · exact (no sat).elim
      · apply (SemanticMinorityGuards.equivalent_exact _).mpr
        have rightWidth := binary_append hb (binary_units (close b g))
        refine ⟨(SemanticMinorityGuards.binary_exact _).mpr widthFull,
          (SemanticMinorityGuards.binary_exact _).mpr rightWidth,fun a => Bool.eq_iff_iff.mpr ⟨units_consequence b g a,?_⟩⟩
        intro model
        have signed : ps ⊆ close b g := by
          intro l used
          apply (forced_exact widthFull (live _ used)).mpr
          intro w satW
          have facts := (law w) ▸ satW
          have known : b.eval w = true ∧ Fixes w ps := by
            simpa only [unitContext,CNF.eval_append,Bool.and_eq_true,eval_unitPins] using facts
          exact known.2 l used
        have member : b.eval a = true ∧ Fixes a (close b g) := by
          simpa only [unitContext,CNF.eval_append,Bool.and_eq_true,eval_unitPins] using model
        have chosen : (unitContext b ps).eval a = true := by
          simp only [unitContext,CNF.eval_append,Bool.and_eq_true,eval_unitPins]
          exact ⟨member.1,fun l used => member.2 l (signed used)⟩
        exact (law a).symm ▸ chosen
  · have no := Bool.eq_false_of_not_eq_true (fun yes => sat (sat_iff.mp yes))
    change (if TwoSAT.solve h then checkedUnits b h k (close b g) else (true,[k])).1 = true ↔ _
    simp [no,show ¬(b ++ g).Satisfiable from sat]

private theorem clause_append (k r : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (k++r) = (k.eval a || r.eval a) := by
  simp only [Clause.eval,List.any_append]

private theorem guarded_eval (k pins : Clause Nat) (a : Nat → Bool) :
    (guardedUnits k pins).eval a = true ↔ k.eval a = true ∨ (unitPins pins).eval a = true := by
  by_cases good : k.eval a = true
  · constructor
    · exact fun _ => Or.inl good
    · intro _
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
      simp [clause_append,good]
  · have no := Bool.eq_false_of_not_eq_true good
    have same : (guardedUnits k pins).eval a = true ↔ (unitPins pins).eval a = true := by
      simp only [guardedUnits,unitPins,CNF.eval_map_eq_true_iff,clause_append,no,Bool.false_or]
    exact same.trans ⟨Or.inr,fun h => h.resolve_left good⟩

theorem inspect_eval {b g : CNF Nat} {k : Clause Nat} (width : Binary (b++g)) (ok : (inspect b g k).1 = true)
    {a : Nat → Bool} (original : b.eval a = true) :
    (inspect b g k).2.eval a = true ↔ k.eval a = true ∨ g.eval a = true := by
  let h := b++g
  cases hsol : TwoSAT.solve h with
  | false =>
    have no : g.eval a ≠ true := by
      intro yes
      have model : h.eval a = true := by simp [h,CNF.eval_append,original,yes]
      have sat := (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨width,a,model⟩
      rw [hsol] at sat
      contradiction
    change (if TwoSAT.solve h then checkedUnits b h k (close b g) else (true,[k])).2.eval a = true ↔ _
    simp [hsol,no,CNF.eval_cons]
  | true =>
    have equality : h.eval a = (unitContext b (close b g)).eval a := by
      change (if TwoSAT.solve h then checkedUnits b h k (close b g) else (true,[k])).1 = true at ok
      rw [ite_eq_left hsol] at ok
      exact ((SemanticMinorityGuards.equivalent_exact _).mp ok).2.2 a
    have same : g.eval a = (unitPins (close b g)).eval a := by
      simpa [h,unitContext,CNF.eval_append,original] using equality
    change (if TwoSAT.solve h then checkedUnits b h k (close b g) else (true,[k])).2.eval a = true ↔ _
    rw [ite_eq_left hsol]
    change (guardedUnits k (close b g)).eval a = true ↔ _
    rw [guarded_eval,same]

end CanonicalResidual.PinSummary.ExteriorScope.GuardUnits
