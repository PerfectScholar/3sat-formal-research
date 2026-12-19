import ResidualCNFParityEliminationConditionalHullTrianglePackingLimit
import ResidualSemanticSupportChoiceMatchingNative

/-! A disjoint parity equation requires at most one zero in a positive Boolean frame. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2450000
set_option maxRecDepth 9100

def oneParity (xs : List Nat) : Bool := xs.length % 2 == 1

theorem oneParity_sum (xs : List Nat) : (xs.map fun _ => true).sum = oneParity xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Bool.add_eq_xor]
    apply Bool.eq_iff_iff.mpr
    simp only [oneParity,List.length_cons,beq_iff_eq]
    have step (b : Bool) : (true ^^ b) = true ↔ b = false := by cases b <;> decide
    rw [step]
    have test (n : Nat) : (n == 1) = false ↔ n ≠ 1 := beq_eq_false_iff_ne
    rw [test]
    omega

def needsZero (e : Eqn) : Bool := !(oneParity e.vars == e.rhs)

def demand (e : Eqn) : Clause Nat := e.vars.map (·,false)

def demands (g : XORSAT.System) : CNF Nat := (g.filter needsZero).map demand

theorem demand_eval (e : Eqn) (a : Potential) :
    (demand e).eval a = true ↔ ∃ x ∈ e.vars,a x = false := by
  rw [Clause.eval_eq_true_iff]
  simp [demand]

theorem needsZero_iff (e : Eqn) : needsZero e = true ↔ oneParity e.vars ≠ e.rhs := by
  simp [needsZero]

theorem demands_forward {g : XORSAT.System} {a : Potential} (legal : g.Holds a) :
    (demands g).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨e,src,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,need⟩ := List.mem_filter.mp src
  apply (demand_eval _ _).mpr
  by_contra no
  have allTrue (v : Nat) (used : v ∈ e.vars) : a v = true := by
    cases read : a v
    · exact (no ⟨v,used,read⟩).elim
    · rfl
  have same : e.vars.map a = e.vars.map (fun _ => true) :=
    List.map_congr_left allTrue
  have fit := legal e listed
  change (e.vars.map a).sum = e.rhs at fit
  rw [same,oneParity_sum] at fit
  exact (needsZero_iff e).mp need fit

private theorem single_zero_sum {xs : List Nat} {v : Nat} (nd : xs.Nodup) (used : v ∈ xs) :
    (xs.map fun u => decide (u ≠ v)).sum = !(xs.map fun _ => true).sum := by
  induction xs with
  | nil => simp at used
  | cons x xs ih =>
    have ds := List.nodup_cons.mp nd
    rcases List.mem_cons.mp used with equal | later
    · subst x
      have same : (xs.map fun u => decide (u ≠ v)) = xs.map (fun _ => true) :=
        List.map_congr_left (fun u hu => decide_eq_true (fun same => ds.1 (same ▸ hu)))
      simp only [List.map_cons,List.sum_cons,ne_eq,not_true_eq_false,decide_false,same,Bool.add_eq_xor]
      cases (xs.map fun _ => true).sum <;> decide
    · have neq : x ≠ v := fun same => ds.1 (same ▸ later)
      simp only [List.map_cons,List.sum_cons,decide_eq_true neq,ih ds.2 later,Bool.add_eq_xor]
      cases (xs.map fun _ => true).sum <;> decide

private theorem normalize_row (e : Eqn) (nd : e.vars.Nodup) (a : Potential)
    (offered : needsZero e = true → (demand e).eval a = true) :
    ∃ b : Potential, e.Holds b ∧ ∀ v, a v = true → b v = true := by
  by_cases ready : oneParity e.vars = e.rhs
  · exact ⟨fun _ => true,(oneParity_sum _).trans ready,fun _ _ => rfl⟩
  · obtain ⟨selected,used,read⟩ := (demand_eval _ _).mp (offered ((needsZero_iff _).mpr ready))
    refine ⟨fun u => decide (u ≠ selected), ?_, ?_⟩
    · change (e.vars.map fun u => decide (u ≠ selected)).sum = e.rhs
      rw [single_zero_sum nd used,oneParity_sum]
      have opposite (u v : Bool) (different : u ≠ v) : (!u) = v := by
        cases u <;> cases v <;> simp_all
      exact opposite _ _ ready
    · intro v old
      exact decide_eq_true fun equal => Bool.false_ne_true (read.symm.trans (equal ▸ old))

theorem disjoint_choices_lift {g : XORSAT.System} {a : Potential}
    (distinct : (g.flatMap AffineEquation.vars).Nodup) (choices : (demands g).eval a = true) :
    ∃ b : Potential, g.Holds b ∧ ∀ v, a v = true → b v = true := by
  induction g with
  | nil => exact ⟨a,fun _ used => (List.not_mem_nil used).elim,fun _ h => h⟩
  | cons e tail ih =>
    obtain ⟨headDistinct,tailDistinct,apart⟩ := List.nodup_append.mp distinct
    have remaining : (demands tail).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨d,src,rfl⟩ := List.mem_map.mp used
      obtain ⟨dTail,need⟩ := List.mem_filter.mp src
      exact (CNF.eval_eq_true_iff ..).mp choices _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ dTail,need⟩))
    obtain ⟨forTail,tailFit,tailUp⟩ := ih tailDistinct remaining
    obtain ⟨forHead,headFit,headUp⟩ := normalize_row e headDistinct a (fun need =>
      (CNF.eval_eq_true_iff ..).mp choices _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨List.mem_cons_self,need⟩)))
    classical
    let lifted (v : Nat) : Bool := if v ∈ e.vars then forHead v else forTail v
    refine ⟨lifted,?_,fun v old => ?_⟩
    · intro d used
      rcases List.mem_cons.mp used with rfl | rest
      · have same : d.vars.map lifted = d.vars.map forHead :=
          List.map_congr_left (fun v hv => by simp [lifted,hv])
        change (d.vars.map lifted).sum = d.rhs
        rw [same]
        exact headFit
      · have same : d.vars.map lifted = d.vars.map forTail := by
          apply List.map_congr_left
          intro v hv
          have away : v ∉ e.vars := fun hm => apart v hm v (List.mem_flatMap.mpr ⟨d,rest,hv⟩) rfl
          simp [lifted,away]
        change (d.vars.map lifted).sum = d.rhs
        rw [same]
        exact tailFit d rest
    · by_cases near : v ∈ e.vars
      · simpa [lifted,near] using headUp v old
      · simpa [lifted,near] using tailUp v old

def Positive (f : CNF Nat) : Prop :=
  ∀ r ∈ f, 0 < r.length ∧ r.length ≤ 2 ∧ ∀ l ∈ r,l.2 = true

theorem positive_up {f : CNF Nat} (positive : Positive f) {a b : Potential}
    (up : ∀ v,a v = true → b v = true) (model : f.eval a = true) : f.eval b = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨l,hl,check⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  have sign := (positive r used).2.2 l hl
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by rw [sign]; exact up _ (check.trans sign)⟩

theorem demands_exact {s : State} (distinct : (s.1.flatMap AffineEquation.vars).Nodup)
    (positive : Positive s.2) :
    (∃ a : Potential,s.2.eval a = true ∧ (demands s.1).eval a = true) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,frame,needed⟩
    obtain ⟨b,solution,up⟩ := disjoint_choices_lift distinct needed
    exact ⟨b,solution,positive_up positive up frame⟩
  · rintro ⟨a,legal,frame⟩
    exact ⟨a,frame,demands_forward legal⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching
