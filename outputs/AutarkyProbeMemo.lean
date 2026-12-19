import AutarkyProbe

/-! Install the probe normalizer in the certified shared worklist. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset

private def prepareCharged (f : CNF Nat) (eligible : Finset Nat) : Finset Nat × Nat :=
  runProbes f (eligible.card + 1) eligible

def probeMemoStepCharged (f : CNF Nat) (eligible : Finset Nat) : Action (Finset Nat) × Nat :=
  let pre := prepareCharged f eligible
  match memoStep f pre.1 with
  | .answer ans => (.answer ans, pre.2 + 1)
  | .branch children =>
    let cooked := children.map (prepareCharged f)
    (.branch (cooked.map Prod.fst), pre.2 + 3 + (cooked.map Prod.snd).sum)

def probeMemoStep (f : CNF Nat) (eligible : Finset Nat) : Action (Finset Nat) :=
  (probeMemoStepCharged f eligible).1

theorem probeMemoStep_eq (f : CNF Nat) (eligible : Finset Nat) :
    probeMemoStep f eligible = match memoStep f (prepare f eligible) with
      | .answer ans => .answer ans
      | .branch children => .branch (children.map (prepare f)) := by
  have first (a : Finset Nat) : (prepareCharged f a).1 = prepare f a := rfl
  cases h : memoStep f (prepare f eligible) <;>
    simp [probeMemoStep, probeMemoStepCharged, first, h, List.map_map, Function.comp_def]

private theorem probe_branch {f : CNF Nat} {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : probeMemoStep f eligible = .branch children) :
    ∃ before, memoStep f (prepare f eligible) = .branch before ∧ children = before.map (prepare f) := by
  rw [probeMemoStep_eq] at step
  cases raw : memoStep f (prepare f eligible) with
  | answer a => simp [raw] at step
  | branch kids => exact ⟨kids, rfl, by simpa [raw, eq_comm] using step⟩

theorem probeChild_subset {f : CNF Nat} {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : probeMemoStep f eligible = .branch children) {q : Finset Nat} (inList : q ∈ children) : q ⊆ eligible := by
  obtain ⟨before, raw, rfl⟩ := probe_branch step
  obtain ⟨p, present, rfl⟩ := List.mem_map.mp inList
  exact (prepare_subset f p).trans ((memoChild_subset raw present).trans (prepare_subset f eligible))

theorem probeMemoStep_certificate (f : CNF Nat) :
    Certificate (probeMemoStep f) (Feasible f) (fun eligible => (conflicts f eligible).card) := by
  constructor
  · intro eligible answer step
    rw [probeMemoStep_eq] at step
    cases raw : memoStep f (prepare f eligible) with
    | answer b =>
      have same : b = answer := by simpa [raw] using step
      subst b
      exact ((memoStep_certificate f).answer raw).trans (prepare_sound f eligible)
    | branch children => simp [raw] at step
  · intro eligible children q step member yes
    exact feasible_mono (probeChild_subset step member) yes
  · intro eligible children step yes
    obtain ⟨before, raw, rfl⟩ := probe_branch step
    obtain ⟨q, member, works, decreases⟩ := (memoStep_certificate f).witnessProgress raw
      ((prepare_sound f eligible).mpr yes)
    refine ⟨prepare f q, List.mem_map.mpr ⟨q, member, rfl⟩, (prepare_sound f q).mpr works, ?_⟩
    have one := Finset.card_le_card (conflicts_mono f (prepare_subset f q))
    have two := Finset.card_le_card (conflicts_mono f (prepare_subset f eligible))
    omega

def prepareBudget (f : CNF Nat) (eligible : Finset Nat) : Nat :=
  (eligible.card + 1) * (2 + 2 * (conflicts f eligible).card)

private theorem budget_mono (f : CNF Nat) {a b : Finset Nat} (sub : a ⊆ b) :
    prepareBudget f a ≤ prepareBudget f b := by
  have count := Finset.card_le_card (conflicts_mono f sub)
  exact Nat.mul_le_mul (Nat.add_le_add_right (Finset.card_le_card sub) 1) (by omega)

/-- One state causes at most three probe normalizations and three ordinary closures. -/
theorem probeMemoStep_charge (f : CNF Nat) (eligible : Finset Nat) :
    (probeMemoStepCharged f eligible).2 ≤ 3 * prepareBudget f eligible + 3 := by
  have pre : (prepareCharged f eligible).2 ≤ prepareBudget f eligible := runProbes_charge _ _ _
  cases raw : memoStep f (prepare f eligible) with
  | answer ans =>
    have h : memoStep f (prepareCharged f eligible).1 = .answer ans := raw
    simp only [probeMemoStepCharged, h]
    omega
  | branch children =>
    have charged (p : Finset Nat) (hp : p ∈ children) :
        (prepareCharged f p).2 ≤ prepareBudget f eligible :=
      (runProbes_charge f _ _).trans (budget_mono f ((memoChild_subset raw hp).trans (prepare_subset f eligible)))
    obtain ⟨v, _, shape⟩ := memoStep_branch raw
    rw [shape] at charged
    have left := charged _ (List.mem_cons_self ..)
    have right := charged _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h : memoStep f (prepareCharged f eligible).1 = .branch children := raw
    simp only [probeMemoStepCharged, h, shape, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

private theorem trace_subset (f : CNF Nat) (eligible : Finset Nat) (fuel : Nat) (done pending : List (Finset Nat))
    (inside : ∀ q ∈ done ++ pending, q ⊆ eligible) :
    ∀ q ∈ callTrace (probeMemoStep f) fuel done pending, q ⊆ eligible := by
  induction fuel generalizing done pending with
  | zero =>
    cases pending <;> simp [callTrace, runLogged]
  | succ fuel ih =>
    cases pending with
    | nil => simp [callTrace, runLogged]
    | cons key todo =>
      have current := inside key (List.mem_append_right _ (List.mem_cons_self ..))
      have advanced : ∀ q ∈ (key :: done) ++ todo, q ⊆ eligible := by
        intro q member
        apply inside q
        simp only [List.cons_append, List.mem_cons, List.mem_append] at member ⊢
        tauto
      intro q hit
      cases step : probeMemoStep f key with
      | answer answer =>
        cases answer
        · change q ∈ (runLogged (probeMemoStep f) (fuel + 1) done (key :: todo)).2 at hit
          simp only [runLogged, step, List.mem_cons] at hit
          rcases hit with rfl | later
          · exact current
          · exact ih _ _ advanced q later
        · have same : q = key := by simpa [callTrace, runLogged, step] using hit
          simpa only [same] using current
      | branch children =>
        have expanded : ∀ p ∈ (key :: done) ++ discover (key :: done) todo children, p ⊆ eligible := by
          intro p member
          rcases (memDiscover _ _ _ _).mp member with old | child
          · exact advanced p old
          · exact (probeChild_subset step child).trans current
        change q ∈ (runLogged (probeMemoStep f) (fuel + 1) done (key :: todo)).2 at hit
        simp only [runLogged, step, List.mem_cons] at hit
        rcases hit with rfl | later
        · exact current
        · exact ih _ _ expanded q later

private theorem sum_charge_le (f : CNF Nat) (eligible : Finset Nat) (keys : List (Finset Nat))
    (inside : ∀ q ∈ keys, q ⊆ eligible) :
    (keys.map fun q => (probeMemoStepCharged f q).2).sum ≤ keys.length * (3 * prepareBudget f eligible + 3) := by
  induction keys with
  | nil => simp
  | cons key rest ih =>
    have localBudget : (probeMemoStepCharged f key).2 ≤ 3 * prepareBudget f eligible + 3 :=
      (probeMemoStep_charge f key).trans (by
        have below := budget_mono f (inside key (List.mem_cons_self ..))
        omega)
    have remaining := ih (fun q used => inside q (List.mem_cons_of_mem _ used))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm (rest.length * (3 * prepareBudget f eligible + 3))]
    exact Nat.add_le_add localBudget remaining

/-- The sum of scheduled closure calls at the root and all expanded keys. -/
def probeTraceCharge (f : CNF Nat) (fuel : Nat) : Nat :=
  let root := prepareCharged f (allMarks f)
  let keys := callTrace (probeMemoStep f) fuel [] [root.1]
  root.2 + (keys.map fun q => (probeMemoStepCharged f q).2).sum

theorem probeTraceCharge_le (f : CNF Nat) (fuel : Nat) :
    let budget := prepareBudget f (allMarks f)
    let keys := callTrace (probeMemoStep f) fuel [] [prepare f (allMarks f)]
    probeTraceCharge f fuel ≤ budget + keys.length * (3 * budget + 3) := by
  let eligible := allMarks f
  let pending := [prepare f eligible]
  have within : ∀ q ∈ [] ++ pending, q ⊆ eligible := by
    intro q h
    change q ∈ [prepare f eligible] at h
    rw [List.mem_singleton.mp h]
    exact prepare_subset f eligible
  exact Nat.add_le_add (runProbes_charge f _ eligible)
    (sum_charge_le f eligible _ (trace_subset f eligible fuel [] pending within))

def probeMemoAutarky (f : CNF Nat) : Option Bool :=
  let eligible := allMarks f
  explore (probeMemoStep f) (2 ^ eligible.card) [] [prepare f eligible]

theorem probeMemoAutarky_correct (f : CNF Nat) :
    ∃ answer, probeMemoAutarky f = some answer ∧ (answer = true ↔ NonemptyAutarky f) := by
  let eligible := allMarks f
  let pool := eligible.powerset.toList
  have root : prepare f eligible ∈ pool :=
    Finset.mem_toList.mpr (Finset.mem_powerset.mpr (prepare_subset _ _))
  have closed : ∀ q ∈ pool, ∀ children, probeMemoStep f q = .branch children → children ⊆ pool := by
    intro q hq children step child present
    have sub := Finset.mem_powerset.mp (Finset.mem_toList.mp hq)
    exact Finset.mem_toList.mpr (Finset.mem_powerset.mpr ((probeChild_subset step present).trans sub))
  have enough : pool.length ≤ 2 ^ eligible.card := by simp [pool, Finset.card_powerset]
  obtain ⟨ans, ran, correct⟩ := solveWithKeyBound (probeMemoStep_certificate f) _ pool root closed _ enough
  exact ⟨ans, ran, correct.trans ((prepare_sound f eligible).trans (feasible_iff_autarky f))⟩

def probeMemoThreeSAT (f : CNF Nat) : Bool := (probeMemoAutarky (saturateThreeSAT f)).getD false

theorem probeMemoThreeSAT_correct (f : CNF Nat) : probeMemoThreeSAT f = true ↔ f ∈ ThreeSAT := by
  obtain ⟨answer, ran, correct⟩ := probeMemoAutarky_correct (saturateThreeSAT f)
  have width : ∀ c ∈ saturateThreeSAT f, c.length ≤ 3 :=
    saturate_width _ (fun c hc => ((SupportBlindReduction.reduceThreeSAT_shape f).1 c hc).1.le)
  change (probeMemoAutarky (saturateThreeSAT f)).getD false = true ↔ _
  rw [ran, ← saturateThreeSAT_correct f]
  exact correct.trans (and_iff_right width).symm

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.probeMemoStep_certificate
#print axioms AutarkyConflictSearch.probeMemoStep_charge
#print axioms AutarkyConflictSearch.probeTraceCharge_le
#print axioms AutarkyConflictSearch.probeMemoThreeSAT_correct
