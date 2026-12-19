import AutarkySignatures

/-! A component worklist measure based on distinct normalized conflict outcomes. -/

namespace SharedResidualSearch

open AmortizedBitSearch

private theorem discover_mass_le {Q : Type} [DecidableEq Q] (weight : Q → Nat)
    (done pending children : List Q) :
    mass weight (discover done pending children) ≤ mass weight pending + mass weight children := by
  induction children generalizing pending with
  | nil => simp [discover, mass]
  | cons child rest ih =>
    by_cases seen : child ∈ done ++ pending
    · have later := ih pending
      simp only [discover, seen, ite_true, mass]
      omega
    · have later := ih (child :: pending)
      simp only [mass] at later
      simp only [discover, seen, ite_false, mass]
      omega

theorem trace_length_le_mass {Q : Type} [DecidableEq Q] (reduce : Q → Action Q) (weight : Q → Nat)
    (localBudget : ∀ q, 1 + mass weight (reduce q).children ≤ weight q)
    (fuel : Nat) (done pending : List Q) :
    (callTrace reduce fuel done pending).length ≤ mass weight pending := by
  induction fuel generalizing done pending with
  | zero => cases pending <;> simp [callTrace, runLogged]
  | succ fuel ih =>
    cases pending with
    | nil => simp [callTrace, runLogged, mass]
    | cons q todo =>
      have budget := localBudget q
      cases step : reduce q with
      | answer b =>
        simp only [step, Action.children, mass, Nat.add_zero] at budget
        cases b
        · have later := ih (q :: done) todo
          simp only [callTrace, runLogged, step, List.length_cons, mass] at later ⊢
          omega
        · simp only [callTrace, runLogged, step, List.length_cons, List.length_nil, mass]
          omega
      | branch children =>
        let next := discover (q :: done) todo children
        have addition : mass weight next ≤ mass weight todo + mass weight children := discover_mass_le _ _ _ _
        have later := ih (q :: done) next
        simp only [step, Action.children] at budget
        simp only [callTrace, runLogged, step, List.length_cons, mass] at later ⊢
        dsimp only [next] at later addition
        omega

end SharedResidualSearch

namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib.Logic.PL Finset

private def sizeFactor (eligible : Finset Nat) : Nat := max 1 (2 * eligible.card - 1)

def signaturePotential (f : CNF Nat) (eligible : Finset Nat) : Nat :=
  sizeFactor eligible * 2 ^ signatureRank f eligible

theorem signaturePotential_formula (f : CNF Nat) (eligible : Finset Nat) :
    signaturePotential f eligible = max 1 (2 * eligible.card - 1) * 2 ^ signatureRank f eligible := rfl

private theorem potential_positive (f : CNF Nat) (eligible : Finset Nat) : 1 ≤ signaturePotential f eligible := by
  have factor : 1 ≤ sizeFactor eligible := le_max_left ..
  have power : 1 ≤ 2 ^ signatureRank f eligible := Nat.pow_pos (by decide)
  simpa [signaturePotential] using Nat.mul_le_mul factor power

private theorem mass_card_disjoint (items : List (Finset Nat)) (eligible : Finset Nat)
    (separate : items.Pairwise Disjoint) (sub : ∀ c ∈ items, c ⊆ eligible) :
    mass Finset.card items ≤ eligible.card := by
  induction items generalizing eligible with
  | nil => simp [mass]
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp separate
    have firstSub := sub first (by simp)
    have restSub (c : Finset Nat) (hc : c ∈ rest) : c ⊆ eligible \ first := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨sub c (List.mem_cons_of_mem _ hc) hp,
        fun belongs => Finset.disjoint_left.mp (head _ hc) belongs hp⟩
    have tailBound := ih (eligible \ first) tail restSub
    rw [Finset.card_sdiff_of_subset firstSub] at tailBound
    have headBound := Finset.card_le_card firstSub
    simp only [mass]
    omega

private theorem factors_sum (items : List (Finset Nat)) (used : ∀ c ∈ items, c.Nonempty) :
    mass sizeFactor items + items.length = 2 * mass Finset.card items := by
  induction items with
  | nil => simp [mass]
  | cons first rest ih =>
    have positive := Finset.card_pos.mpr (used first (by simp))
    have formula : sizeFactor first = 2 * first.card - 1 := by
      unfold sizeFactor
      rw [max_eq_right (by omega)]
    have tail := ih (fun c hc => used c (List.mem_cons_of_mem _ hc))
    simp only [formula, mass, List.length_cons]
    omega

private theorem component_budget (f : CNF Nat) (eligible : Finset Nat)
    (split : 2 ≤ (componentList f (prepare f eligible)).length) :
    1 + mass (signaturePotential f) (componentList f (prepare f eligible)) ≤ signaturePotential f eligible := by
  let allowed := prepare f eligible
  let parts := componentList f allowed
  let power := 2 ^ signatureRank f eligible
  have sub (c : Finset Nat) (used : c ∈ parts) : c ⊆ eligible :=
    (liveComponents_subset (mem_componentList.mp used)).trans (prepare_subset f eligible)
  have used (c : Finset Nat) (hc : c ∈ parts) : c.Nonempty := liveComponents_nonempty (mem_componentList.mp hc)
  have unique : parts.Nodup := List.nodup_dedup _
  have separate : parts.Pairwise Disjoint := by
    apply List.Pairwise.imp_of_mem _ unique
    intro c d cIn dIn different
    exact liveComponents_disjoint (mem_componentList.mp cIn) (mem_componentList.mp dIn) different
  have total := mass_card_disjoint parts eligible separate sub
  have coefficients := factors_sum parts used
  have lengthBound : 2 ≤ parts.length := split
  have spare : mass sizeFactor parts + 1 ≤ sizeFactor eligible := by
    have bound : mass sizeFactor parts + 1 ≤ 2 * eligible.card - 1 := by omega
    exact bound.trans (le_max_right ..)
  have budget : mass (signaturePotential f) parts ≤ power * mass sizeFactor parts := by
    rw [← massScale]
    apply massMono
    intro c hc
    unfold signaturePotential
    rw [Nat.mul_comm power]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (signatureRank_mono f (sub c hc)))
  have positive : 1 ≤ power := Nat.pow_pos (by decide)
  calc
    _ ≤ 1 + power * mass sizeFactor parts := Nat.add_le_add_left budget _
    _ ≤ power + power * mass sizeFactor parts := Nat.add_le_add_right positive _
    _ = power * (mass sizeFactor parts + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ power * sizeFactor eligible := Nat.mul_le_mul_left _ spare
    _ = _ := Nat.mul_comm ..

private theorem positive_rank_card (f : CNF Nat) (eligible : Finset Nat)
    (positive : 0 < signatureRank f eligible) : 2 ≤ eligible.card := by
  obtain ⟨outcome, present⟩ := Finset.card_pos.mp positive
  obtain ⟨v, live, _⟩ := Finset.mem_image.mp present
  have both := (mem_conflicts.mp live).2
  have different : original v ≠ complement v := by
    simp only [original, complement]
    omega
  exact Finset.one_lt_card.mpr ⟨_, both.1, _, both.2, different⟩

private theorem conflict_budget (f : CNF Nat) (eligible : Finset Nat) {children : List (Finset Nat)}
    (step : probeMemoStep f eligible = .branch children) :
    1 + mass (signaturePotential f) children ≤ signaturePotential f eligible := by
  obtain ⟨a, b, rfl, dropA, dropB⟩ := probeMemoStep_signature_branches step
  let k := signatureRank f eligible
  let scale := 2 ^ (k - 1)
  let coefficient := sizeFactor eligible - 1
  have positive : 0 < k := (Nat.zero_le _).trans_lt dropA
  have two := positive_rank_card f eligible positive
  have below (c : Finset Nat) (here : c ∈ [a, b]) (drop : signatureRank f c < k) :
      signaturePotential f c ≤ coefficient * scale := by
    have sub := probeChild_subset step here
    have size : c.card < eligible.card := by
      by_contra! opposite
      have eq := Finset.eq_of_subset_of_card_le sub opposite
      rw [eq] at drop
      exact (Nat.lt_irrefl k) drop
    have factor : sizeFactor c ≤ coefficient := by
      dsimp [coefficient, sizeFactor]
      omega
    exact Nat.mul_le_mul factor (Nat.pow_le_pow_right (by decide) (by omega))
  have boundA := below a (by simp) dropA
  have boundB := below b (by simp) dropB
  have twice : scale + scale = 2 ^ k := by
    have expand : k = (k - 1) + 1 := by omega
    calc
      _ = 2 ^ ((k - 1) + 1) := by simp [scale, Nat.pow_succ, Nat.mul_two]
      _ = _ := congrArg (fun n : Nat => 2 ^ n) expand.symm
  have one : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
  have coefficient_succ : coefficient + 1 = sizeFactor eligible := by
    have positiveFactor : 1 ≤ sizeFactor eligible := le_max_left ..
    dsimp [coefficient]
    omega
  have combined : mass (signaturePotential f) [a, b] ≤ coefficient * 2 ^ k := by
    rw [← twice, Nat.mul_add]
    simpa [mass] using Nat.add_le_add boundA boundB
  calc
    _ ≤ 1 + coefficient * 2 ^ k := Nat.add_le_add_left combined _
    _ ≤ 2 ^ k + coefficient * 2 ^ k := Nat.add_le_add_right one _
    _ = (coefficient + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ = _ := by rw [coefficient_succ]; rfl

theorem component_signature_local_budget (f : CNF Nat) (eligible : Finset Nat) :
    1 + mass (signaturePotential f) (componentStep f eligible).children ≤ signaturePotential f eligible := by
  by_cases split : 2 ≤ (componentList f (prepare f eligible)).length
  · simpa only [componentStep, split, ite_true, Action.children] using component_budget f eligible split
  · simp only [componentStep, split, ite_false]
    cases step : probeMemoStep f eligible with
    | answer b => simpa [Action.children, mass] using potential_positive f eligible
    | branch children => exact conflict_budget f eligible step

theorem componentTrace_le_signaturePotential (f : CNF Nat) (fuel : Nat) (eligible : Finset Nat) :
    (callTrace (componentStep f) fuel [] [eligible]).length ≤ signaturePotential f eligible := by
  simpa [mass] using trace_length_le_mass (componentStep f) (signaturePotential f)
    (component_signature_local_budget f) fuel [] [eligible]

theorem componentExpansions_le_signaturePotential (f : CNF Nat) :
    componentExpansions f ≤ mass (signaturePotential f) (componentList f (prepare f (allMarks f))) := by
  have bound (parts : List (Finset Nat)) :
      (parts.map fun c => (callTrace (componentStep f) (2 ^ c.card) [] [c]).length).sum ≤
        mass (signaturePotential f) parts := by
    induction parts with
    | nil => simp [mass]
    | cons c rest ih =>
      simpa only [List.map_cons, List.sum_cons, mass] using
        Nat.add_le_add (componentTrace_le_signaturePotential f (2 ^ c.card) c) ih
  exact bound _

end AutarkyConflictSearch

#print axioms SharedResidualSearch.trace_length_le_mass
#print axioms AutarkyConflictSearch.component_signature_local_budget
#print axioms AutarkyConflictSearch.componentExpansions_le_signaturePotential
