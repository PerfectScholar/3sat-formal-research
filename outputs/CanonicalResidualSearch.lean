import CanonicalResidual
import RankedResidualWorklist
import PvsNPNativeBridge

/-! Memoize unresolved clauses, propagate units, and discard covered siblings. -/
namespace CanonicalResidual

open Cslib Cslib.Complexity Cslib.Logic.PL Finset AmortizedBitSearch SharedResidualSearch

def units (f : Key) : Finset (Literal Nat) :=
  f.biUnion fun c => if c.card = 1 then c else ∅

theorem mem_units {f : Key} {l : Literal Nat} : l ∈ units f ↔ ({l} : Row) ∈ f := by
  rw [units, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, included⟩
    by_cases one : c.card = 1
    · have hit : l ∈ c := by simpa [one] using included
      have eq : ({l} : Row) = c :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hit) (by simp [one])
      exact eq.symm ▸ hc
    · simp [one] at included
  · intro h
    exact ⟨{l}, h, by simp⟩

def unitVars (f : Key) : Finset Nat := (units f).image Prod.fst

private theorem chosen_unit (f : Key) (live : (unitVars f).Nonempty) :
    ({((unitVars f).min' live, decide (((unitVars f).min' live, true) ∈ units f))} : Row) ∈ f := by
  let v := (unitVars f).min' live
  have uses := Finset.min'_mem (unitVars f) live
  obtain ⟨⟨w, b⟩, present, same⟩ := Finset.mem_image.mp uses
  change w = v at same
  subst w
  change ({(v, decide ((v, true) ∈ units f))} : Row) ∈ f
  by_cases positive : (v, true) ∈ units f
  · simp only [positive, decide_true]
    exact mem_units.mp positive
  · have negative : (v, false) ∈ units f := by cases b <;> simp_all
    simpa only [decide_eq_false (p := (v, true) ∈ units f) positive] using mem_units.mp negative

def keepBranches (left right : Key) : List Key :=
  if Covers left right then [left]
  else if Covers right left then [right]
  else [left, right]

theorem keepBranches_subset (left right : Key) : keepBranches left right ⊆ [left, right] := by
  unfold keepBranches
  split
  · simp
  · split <;> simp

theorem keepBranches_length (left right : Key) : (keepBranches left right).length ≤ 2 := by
  unfold keepBranches
  split
  · simp
  · split <;> simp

theorem keepBranches_sat (left right : Key) :
    (∃ k ∈ keepBranches left right, Sat k) ↔ Sat left ∨ Sat right := by
  unfold keepBranches
  split
  · rename_i covers
    simp only [List.mem_singleton, exists_eq_left]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨a, sat⟩ => ⟨a, covers_holds covers sat⟩)⟩
  · split
    · rename_i _ covers
      simp only [List.mem_singleton, exists_eq_left]
      exact ⟨Or.inr, fun h => h.elim (fun ⟨a, sat⟩ => ⟨a, covers_holds covers sat⟩) id⟩
    · simp

def step (f : Key) : Action Key :=
  if ∅ ∈ f then .answer false
  else if live : (unitVars f).Nonempty then
    let v := (unitVars f).min' live
    .branch [restrict f v (decide ((v, true) ∈ units f))]
  else if live : (vars f).Nonempty then
    let v := (vars f).min' live
    .branch (keepBranches (restrict f v false) (restrict f v true))
  else .answer true

private theorem no_empty_no_vars {f : Key} (notEmpty : (∅ : Row) ∉ f)
    (noVars : ¬ (vars f).Nonempty) : f = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have rowLive : c.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun eq => notEmpty (eq ▸ hc)
  obtain ⟨⟨v, s⟩, yes⟩ := rowLive
  exact noVars ⟨v, mem_vars.mpr ⟨c, hc, s, yes⟩⟩

private theorem step_spec (f : Key) :
    match step f with
    | .answer b => b = true ↔ Sat f
    | .branch children =>
      children.length ≤ 2 ∧
      (∀ k ∈ children, (vars k).card < (vars f).card) ∧
      (Sat f ↔ ∃ k ∈ children, Sat k) := by
  by_cases empty : (∅ : Row) ∈ f
  · simp only [step, empty, ite_true]
    have no : ¬ Sat f := by
      rintro ⟨a, model⟩
      obtain ⟨l, bad, _⟩ := model ∅ empty
      exact Finset.notMem_empty l bad
    simp [no]
  · by_cases live : (unitVars f).Nonempty
    · simp only [step, empty, ite_false, live, dite_true]
      let v := (unitVars f).min' live
      let b := decide ((v, true) ∈ units f)
      have picked : ({(v,b)} : Row) ∈ f := chosen_unit f live
      have occurs : v ∈ vars f := mem_vars.mpr ⟨{(v,b)}, picked, b, by simp⟩
      refine ⟨by simp, ?_, ?_⟩
      · intro k hk
        obtain rfl := List.mem_singleton.mp hk
        exact vars_restrict_lt f occurs b
      · simpa using (sat_unit f picked).symm
    · by_cases varsLive : (vars f).Nonempty
      · simp only [step, empty, ite_false, live, dite_false, varsLive, dite_true]
        let v := (vars f).min' varsLive
        have occurs := Finset.min'_mem (vars f) varsLive
        refine ⟨keepBranches_length _ _, ?_, (sat_split f v).trans (keepBranches_sat _ _).symm⟩
        intro k hk
        have member := keepBranches_subset _ _ hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact vars_restrict_lt f occurs false
        · exact vars_restrict_lt f occurs true
      · simp only [step, empty, ite_false, live, dite_false, varsLive]
        have eqEmpty := no_empty_no_vars empty varsLive
        refine ⟨?_, fun _ => trivial⟩
        exact fun _ => ⟨fun _ => false, by simp [eqEmpty, Holds]⟩

theorem step_certificate : Certificate step Sat (fun k => (vars k).card) := by
  constructor
  · intro f answer h
    simpa only [h] using step_spec f
  · intro f children k h used model
    have spec := step_spec f
    rw [h] at spec
    exact spec.2.2.mpr ⟨k, used, model⟩
  · intro f children h model
    have spec := step_spec f
    rw [h] at spec
    obtain ⟨k, used, sat⟩ := spec.2.2.mp model
    exact ⟨k, used, sat, spec.2.1 k used⟩

theorem step_decreases (f k : Key) (used : k ∈ (step f).children) :
    (vars k).card < (vars f).card := by
  cases h : step f with
  | answer b => simp [h, Action.children] at used
  | branch children =>
    have spec := step_spec f
    rw [h] at spec
    exact spec.2.1 k (by simpa [h, Action.children] using used)

theorem step_binary (f : Key) : (step f).children.length ≤ 2 := by
  cases h : step f with
  | answer b => simp [Action.children]
  | branch children =>
    have spec := step_spec f
    rw [h] at spec
    simpa [h, Action.children] using spec.1

def solve (f : Key) : Bool := (explore step (2 ^ ((vars f).card + 1)) [] [f]).getD false

theorem solve_correct (f : Key) : solve f = true ↔ Sat f := by
  obtain ⟨result, ran, yes⟩ := solveWithBinaryRank step_certificate step_decreases step_binary f
  unfold solve
  rw [ran]
  exact yes

def decideThreeSAT (f : CNF Nat) : Bool :=
  (f.all fun c => decide (c.length ≤ 3)) && solve (encode f)

theorem decideThreeSAT_correct (f : CNF Nat) : decideThreeSAT f = true ↔ f ∈ ThreeSAT := by
  change decideThreeSAT f = true ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
  simp [decideThreeSAT, Bool.and_eq_true, List.all_eq_true, solve_correct, sat_encode]

end CanonicalResidual

#print axioms CanonicalResidual.step_certificate
#print axioms CanonicalResidual.decideThreeSAT_correct
