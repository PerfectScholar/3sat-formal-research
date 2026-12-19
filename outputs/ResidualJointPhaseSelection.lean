import ResidualJointPhaseCover
import ResidualSemanticJointPivot

/-! Choose the lowest-cost covered sublist among all sublists of the four pair phases. -/
namespace CanonicalResidual.JointPhaseSelection

open Cslib.Logic.PL
open JointPhaseCover (Phases covers)
open JointPivot (pool emit)
open SemanticJointPivot (phaseProduct Binary)
open PairProjection (Input localRows outsideRows)

def subchoices : Nat → Phases → List Phases
  | 0, _ => [[]]
  | n+1, fs =>
    let rest := subchoices n fs.tail
    rest ++ fs.head?.elim [] (fun f => rest.map (f :: ·))

theorem subchoices_bound (n : Nat) (fs : Phases) : (subchoices n fs).length ≤ 2^n := by
  induction n generalizing fs with
  | zero => exact le_rfl
  | succ n ih =>
    cases fs with
    | nil =>
      have count := ih []
      simp only [subchoices,List.tail_nil,List.head?_nil,Option.elim_none,List.append_nil,pow_succ]
      omega
    | cons f fs =>
      have count := ih fs
      simp only [subchoices,List.tail_cons,List.head?_cons,Option.elim_some,List.length_append,List.length_map,pow_succ]
      omega

theorem subchoices_sound (n : Nat) {fs gs : Phases} (h : gs ∈ subchoices n fs) : gs.Sublist fs := by
  induction n generalizing fs gs with
  | zero =>
    have empty : gs = [] := List.mem_singleton.mp h
    exact empty ▸ List.nil_sublist _
  | succ n ih =>
    cases fs with
    | nil => exact ih (by simpa [subchoices] using h)
    | cons f fs =>
      simp only [subchoices,List.tail_cons,List.head?_cons,Option.elim_some,List.mem_append] at h
      rcases h with skip | keep
      · exact (ih skip).cons _
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp keep
        exact (ih hg).cons_cons _

theorem subchoices_complete (n : Nat) {fs gs : Phases} (small : fs.length ≤ n) (sub : gs.Sublist fs) :
    gs ∈ subchoices n fs := by
  induction n generalizing fs gs with
  | zero =>
    have empty : fs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
    subst fs
    have none := List.sublist_nil.mp sub
    simp [none,subchoices]
  | succ n ih =>
    cases fs with
    | nil => simpa [subchoices] using ih (fs := []) (by simp) sub
    | cons f fs =>
      have length : fs.length ≤ n := by simpa using small
      simp only [subchoices,List.tail_cons,List.head?_cons,Option.elim_some,List.mem_append]
      rcases List.sublist_cons_iff.mp sub with skip | ⟨g,rfl,rest⟩
      · exact .inl (ih length skip)
      · exact .inr (List.mem_map.mpr ⟨g,ih length rest,rfl⟩)

def covered (fs gs : Phases) : Bool := fs.all fun f => gs.contains f || covers (f,gs)

theorem covered_sound {fs gs : Phases} (h : covered fs gs = true) (a : Nat → Bool) :
    (∃ f ∈ fs, f.eval a = true) → ∃ g ∈ gs, g.eval a = true := by
  rintro ⟨f,hf,yes⟩
  have test := List.all_eq_true.mp h f hf
  simp only [Bool.or_eq_true,List.contains_iff_mem] at test
  rcases test with kept | implied
  · exact ⟨f,kept,yes⟩
  · exact JointPhaseCover.covers_sound implied a yes

theorem covered_complete {fs gs : Phases} (small : gs.length ≤ 4) (wide : ∀ f ∈ fs, Binary f)
    (equivalent : ∀ a : Nat → Bool, (∃ f ∈ fs, f.eval a = true) → ∃ g ∈ gs, g.eval a = true) :
    covered fs gs = true := by
  apply List.all_eq_true.mpr
  intro f hf
  have test := (JointPhaseCover.covers_spec f gs small (wide f hf)).mpr fun a good =>
    equivalent a ⟨f,hf,good⟩
  simp [test]

def allowed (fs : Phases) : List Phases := (subchoices 4 fs).filter (covered fs)

def minimum (xs : List Phases) (g : Phases) : Bool :=
  !(xs.any fun h => decide (phaseProduct h < phaseProduct g))

def best (fs : Phases) : Option Phases := (allowed fs).find? (minimum (allowed fs))

private theorem min_exists {xs : List Phases} {g : Phases} (hg : g ∈ xs) : ∃ r ∈ xs, minimum xs r = true := by
  generalize eq : phaseProduct g = n
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases improved : (xs.any fun h => decide (phaseProduct h < phaseProduct g)) = true
    · obtain ⟨r,hr,less⟩ := List.any_eq_true.mp improved
      exact ih _ ((of_decide_eq_true less).trans_eq eq) hr rfl
    · exact ⟨g,hg,by simp [minimum,improved]⟩

theorem best_mem {fs gs : Phases} (found : best fs = some gs) : gs.Sublist fs ∧ covered fs gs = true := by
  obtain ⟨chosen,tested⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some found)
  exact ⟨subchoices_sound 4 chosen,tested⟩

theorem best_le {fs gs : Phases} (ready : gs ∈ allowed fs) :
    ∃ chosen, best fs = some chosen ∧ phaseProduct chosen ≤ phaseProduct gs := by
  cases found : best fs with
  | none =>
    obtain ⟨r,hr,good⟩ := min_exists ready
    exact ((List.find?_eq_none.mp found) r hr good).elim
  | some r =>
    refine ⟨r,rfl,Nat.le_of_not_gt ?_⟩
    intro better
    have chk := List.find?_some (p := minimum (allowed fs)) found
    have existsBetter : ((allowed fs).any fun h => decide (phaseProduct h < phaseProduct r)) = true :=
      List.any_eq_true.mpr ⟨gs,ready,decide_eq_true better⟩
    simp [minimum,existsBetter] at chk

def prefer (p : Phases × Phases) : Phases := if phaseProduct p.1 ≤ phaseProduct p.2 then p.1 else p.2

def select (p : Input) : Phases :=
  let previous := SemanticJointPivot.select p
  (best (pool p)).elim previous (fun g => prefer (g,previous))

def cost (p : Input) : Nat := phaseProduct (select p)

def eligible (p : Input) : Bool := decide (cost p ≤ (localRows p).length)

def output (p : Input) : CNF Nat := outsideRows p ++ (emit (select p)).map List.dedup

theorem select_sublist (p : Input) : (select p).Sublist (pool p) := by
  cases h : best (pool p) with
  | none => simpa only [select,h,Option.elim_none] using SemanticJointPivot.select_sublist p
  | some g =>
    simp only [select,h,Option.elim_some,prefer]
    split
    · exact (best_mem h).1
    · exact SemanticJointPivot.select_sublist p

theorem select_eval (p : Input) (a : Nat → Bool) :
    (∃ f ∈ select p, f.eval a = true) ↔ ∃ f ∈ pool p, f.eval a = true := by
  cases h : best (pool p) with
  | none => simpa only [select,h,Option.elim_none] using SemanticJointPivot.select_eval p a
  | some g =>
    simp only [select,h,Option.elim_some,prefer]
    split
    · refine ⟨fun ⟨r,hr,good⟩ => ⟨r,(best_mem h).1.subset hr,good⟩,?_⟩
      exact covered_sound (best_mem h).2 a
    · exact SemanticJointPivot.select_eval p a

theorem cost_le_previous (p : Input) : cost p ≤ SemanticJointPivot.summaryCount p := by
  cases h : best (pool p) with
  | none => exact le_of_eq (by simp only [cost,select,h,Option.elim_none,SemanticJointPivot.summaryCount])
  | some g =>
    simp only [cost,select,h,Option.elim_some,prefer,SemanticJointPivot.summaryCount]
    split
    · assumption
    · exact le_rfl

theorem cost_le_covered (p : Input) {g : Phases} (sub : g.Sublist (pool p)) (checked : covered (pool p) g = true) :
    cost p ≤ phaseProduct g := by
  have ready : g ∈ allowed (pool p) := List.mem_filter.mpr ⟨subchoices_complete 4 (by rfl) sub,checked⟩
  obtain ⟨winner,found,cheap⟩ := best_le ready
  simp only [cost,select,found,Option.elim_some,prefer]
  split
  · exact cheap
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge (by assumption))).trans cheap

theorem cost_minimal_binary (p : Input) (wide : ∀ f ∈ pool p, Binary f) {g : Phases}
    (sub : g.Sublist (pool p)) (exactCover : ∀ a : Nat → Bool,
      (∃ f ∈ g, f.eval a = true) ↔ ∃ f ∈ pool p, f.eval a = true) : cost p ≤ phaseProduct g :=
  cost_le_covered p sub (covered_complete (sub.length_le.trans (by rfl)) wide (fun a => (exactCover a).mpr))

theorem accepts_previous (p : Input) (h : SemanticJointPivot.eligible p = true) : eligible p = true :=
  decide_eq_true ((cost_le_previous p).trans (of_decide_eq_true h))

theorem output_length (p : Input) : (output p).length = (outsideRows p).length + cost p := by
  simp only [output,List.length_append,List.length_map,emit,PairProjection.disjoin_length,cost,phaseProduct]

theorem output_rows {p : Input} (h : eligible p = true) : (output p).length ≤ p.1.length := by
  have part := (List.filter_append_perm (PairProjection.touches p.2) p.1).length_eq
  change (localRows p ++ outsideRows p).length = p.1.length at part
  rw [List.length_append] at part
  have small : cost p ≤ (localRows p).length := of_decide_eq_true h
  rw [output_length]
  omega

theorem output_exact (p : Input) (a : Nat → Bool) :
    (output p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  have small : (select p).length ≤ 4 := (select_sublist p).length_le.trans (by rfl)
  rw [output,CNF.eval_append,Bool.and_eq_true,JointPivot.emit_clean_eval _ small a,select_eval,
    JointPivot.pool_eval,← Bool.and_eq_true,← CNF.eval_append]
  exact PairProjection.project_exact p a

theorem output_literals (p : Input) {l : Literal Nat} (found : l ∈ (output p).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 :=
  JointPivot.emitted_literals p _ (select_sublist p).subset found

end CanonicalResidual.JointPhaseSelection

#print axioms CanonicalResidual.JointPhaseSelection.cost_minimal_binary
#print axioms CanonicalResidual.JointPhaseSelection.accepts_previous
#print axioms CanonicalResidual.JointPhaseSelection.output_exact
#print axioms CanonicalResidual.JointPhaseSelection.subchoices_bound
