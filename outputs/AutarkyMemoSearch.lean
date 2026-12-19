import AutarkyConflictSearch
import SharedResidualSearch

/-! Put closed sign sets into the checked finite worklist search. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset

def memoStep (f : CNF Nat) (eligible : Finset Nat) : Action (Finset Nat) :=
  let closed := close f eligible
  if closed.Nonempty then
    match pickConflict f closed with
    | none => .answer true
    | some v => .branch [close f (closed.erase (original v)), close f (closed.erase (complement v))]
  else .answer false

theorem memoStep_branch {f : CNF Nat} {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : memoStep f eligible = .branch children) :
    ∃ v, v ∈ conflicts f (close f eligible) ∧
      children = [close f ((close f eligible).erase (original v)), close f ((close f eligible).erase (complement v))] := by
  by_cases used : (close f eligible).Nonempty
  · cases found : pickConflict f (close f eligible) with
    | none => simp [memoStep, used, found] at step
    | some v =>
      refine ⟨v, pick_mem found, ?_⟩
      simpa [memoStep, used, found, eq_comm] using step
  · simp [memoStep, used] at step

theorem memoChild_subset {f : CNF Nat} {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : memoStep f eligible = .branch children) {child : Finset Nat} (has : child ∈ children) :
    child ⊆ eligible := by
  obtain ⟨v, _, rfl⟩ := memoStep_branch step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl <;>
    exact (close_subset _ _).trans ((Finset.erase_subset _ _).trans (close_subset _ _))

theorem memoChild_closed {f : CNF Nat} {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : memoStep f eligible = .branch children) {child : Finset Nat} (has : child ∈ children) :
    close f child = child := by
  obtain ⟨v, _, rfl⟩ := memoStep_branch step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl <;> apply close_idempotent

theorem memoStep_certificate (f : CNF Nat) :
    Certificate (memoStep f) (Feasible f) (fun eligible => (conflicts f eligible).card) := by
  constructor
  · intro eligible answer step
    by_cases used : (close f eligible).Nonempty
    · cases found : pickConflict f (close f eligible) with
      | none =>
        have yes : Feasible f (close f eligible) :=
          ⟨close f eligible, fun _ h => h, used, close_safe _ _, (pick_none_iff _ _).mp found⟩
        have isTrue : answer = true := by simpa [memoStep, used, found, eq_comm] using step
        simp [isTrue, (feasible_close _ _).mp yes]
      | some v => simp [memoStep, used, found] at step
    · have no : ¬Feasible f eligible := by
        intro yes
        obtain ⟨_, sub, ⟨p, hp⟩, _, _⟩ := (feasible_close _ _).mpr yes
        exact used ⟨p, sub hp⟩
      have isFalse : answer = false := by simpa [memoStep, used, eq_comm] using step
      simp [isFalse, no]
  · intro eligible children child step used yes
    exact feasible_mono (memoChild_subset step used) yes
  · intro eligible children step yes
    obtain ⟨v, active, rfl⟩ := memoStep_branch step
    have before := Finset.card_le_card (conflicts_mono f (close_subset f eligible))
    have smaller (p : Nat) (sign : p = original v ∨ p = complement v) :
        (conflicts f (close f ((close f eligible).erase p))).card < (conflicts f eligible).card :=
      (Finset.card_le_card (conflicts_mono f (close_subset _ _))).trans_lt
        ((conflicts_decrease f active sign).trans_le before)
    rcases (conflict_split f eligible (mem_conflicts.mp active).1).mp yes with left | right
    · exact ⟨_, by simp, (feasible_close _ _).mpr left, smaller _ (Or.inl rfl)⟩
    · exact ⟨_, by simp, (feasible_close _ _).mpr right, smaller _ (Or.inr rfl)⟩

theorem memoSolveWithPool (f : CNF Nat) (eligible : Finset Nat) (pool : List (Finset Nat))
    (root : close f eligible ∈ pool)
    (closed : ∀ q ∈ pool, ∀ children, memoStep f q = .branch children → children ⊆ pool)
    (bound : Nat) (enough : pool.length ≤ bound) :
    ∃ answer, explore (memoStep f) bound [] [close f eligible] = some answer ∧
      (answer = true ↔ Feasible f eligible) := by
  obtain ⟨answer, ran, correct⟩ := solveWithKeyBound (memoStep_certificate f) _ pool root closed bound enough
  exact ⟨answer, ran, correct.trans (feasible_close f eligible)⟩

def memoAutarky (f : CNF Nat) : Option Bool :=
  let eligible := allMarks f
  explore (memoStep f) (2 ^ eligible.card) [] [close f eligible]

theorem memoAutarky_correct (f : CNF Nat) :
    ∃ answer, memoAutarky f = some answer ∧ (answer = true ↔ NonemptyAutarky f) := by
  let eligible := allMarks f
  let pool := eligible.powerset.toList
  have root : close f eligible ∈ pool := Finset.mem_toList.mpr (Finset.mem_powerset.mpr (close_subset _ _))
  have closed : ∀ q ∈ pool, ∀ children, memoStep f q = .branch children → children ⊆ pool := by
    intro q hq children step child has
    have sub := Finset.mem_powerset.mp (Finset.mem_toList.mp hq)
    exact Finset.mem_toList.mpr (Finset.mem_powerset.mpr ((memoChild_subset step has).trans sub))
  have enough : pool.length ≤ 2 ^ eligible.card := by simp [pool, Finset.card_powerset]
  obtain ⟨answer, ran, correct⟩ := memoSolveWithPool f eligible pool root closed _ enough
  exact ⟨answer, ran, correct.trans (feasible_iff_autarky f)⟩

def memoThreeSAT (f : CNF Nat) : Bool := (memoAutarky (saturateThreeSAT f)).getD false

theorem memoThreeSAT_correct (f : CNF Nat) : memoThreeSAT f = true ↔ f ∈ ThreeSAT := by
  obtain ⟨answer, ran, correct⟩ := memoAutarky_correct (saturateThreeSAT f)
  have width : ∀ c ∈ saturateThreeSAT f, c.length ≤ 3 :=
    saturate_width _ (fun c hc => ((SupportBlindReduction.reduceThreeSAT_shape f).1 c hc).1.le)
  change (memoAutarky (saturateThreeSAT f)).getD false = true ↔ _
  rw [ran, ← saturateThreeSAT_correct f]
  exact correct.trans (and_iff_right width).symm

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.memoStep_certificate
#print axioms AutarkyConflictSearch.memoAutarky_correct
#print axioms AutarkyConflictSearch.memoThreeSAT_correct
