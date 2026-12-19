import ResidualChoiceHallProbe

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe

open ConflictTransversal ConflictTransversal.ClassRelaxation
open HallCore

def candidates (q : Input) (d : Nat) : List Pair :=
  let scope := core q d
  (pool q).filter (fun e => scope.contains e.1.1 && scope.contains e.2.1)

theorem candidates_exact {q : Input} {d : Nat} {e : Pair} : e ∈ candidates q d ↔
    e ∈ pool q ∧ e.1.1 ∈ core q d ∧ e.2.1 ∈ core q d := by
  simp only [candidates,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem]

theorem optimum_inside {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card)
    {pick : At q → OptionLabel} (valid : Valid (system q shape) pick)
    (minimum : (doubled (system q shape) pick).card = q.1.1.length - m.colors.card)
    (i : At q) (twice : (pick i).2 ∈ doubled (system q shape) pick) :
    i.val ∈ core q (q.1.1.length - m.colors.card) := by
  have maximum := ordinary_gap shape m largest
  obtain ⟨s,value,least⟩ := exists_least maximum
  apply (core_exact maximum.1 value least i).mpr
  have fit (j : At q) : (pick j).2 ∈ colors q j := offered_color shape j (valid.1 j)
  have quota : gap (colors q) s = ((doubled (system q shape) pick).card : Int) := by
    rw [minimum]
    exact value
  exact repeated_rows_inside (system q shape) pick s (colors q) quota fit (at_most_two_per_class shape valid) twice

def search (q : Input) (d : Nat) : Bool := searchWith q (candidates q d) d

theorem search_exact {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card) :
    search q (q.1.1.length - m.colors.card) = true ↔ HasTransversal q.1 := by
  rw [search,searchWith_exact]
  constructor
  · rintro ⟨es,_,sub,clean,matchable⟩
    exact reserve_sound shape (fun _ h => (candidates_exact.mp (sub h)).1) clean matchable
  · intro sat
    obtain ⟨pick,valid,minimum⟩ := (minimum_exceptions shape sat m largest).1
    obtain ⟨es,size,sub,clean,matchable,inside⟩ := extract_plan_scoped shape valid
      (core q (q.1.1.length - m.colors.card)) (optimum_inside shape m largest valid minimum)
    exact ⟨es,size.trans minimum,fun _ he => candidates_exact.mpr ⟨sub he,inside _ he⟩,clean,matchable⟩

def solve (cap : Nat) (q : Input) : Option Bool := (measure q cap).map (search q)

theorem solve_same {q : Input} (shape : Shape q) (cap : Nat) : solve cap q = Deficit.solve cap q := by
  obtain ⟨m,largest⟩ := exists_maximum shape
  let d := q.1.1.length - m.colors.card
  by_cases enough : d ≤ cap
  · have query : measure q cap = some d := (measure_exact shape m largest cap).trans (ite_eq_left enough)
    have same : search q d = Deficit.search q d := Bool.eq_iff_iff.mpr
      ((search_exact shape m largest).trans (Deficit.search_exact shape m largest).symm)
    simp [solve,Deficit.solve,query,same]
  · have query : measure q cap = none := (measure_exact shape m largest cap).trans (ite_eq_right enough)
    simp [solve,Deficit.solve,query]

theorem solve_exact {q : Input} (shape : Shape q) {cap : Nat} {b : Bool} (answer : solve cap q = some b) :
    b = true ↔ HasTransversal q.1 := solve_sound shape ((solve_same shape cap).symm ▸ answer)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe
