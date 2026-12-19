import AutarkyEncoding

/-! Closure before branching, with a budget on unresolved sign pairs. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib Cslib.Complexity Cslib.Logic.PL Finset

def allMarks (f : CNF Nat) : Finset Nat :=
  f.vars.toFinset.biUnion fun v => {original v, complement v}

theorem mem_allMarks {f : CNF Nat} {p : Nat} :
    p ∈ allMarks f ↔ ∃ v ∈ f.vars, ∃ s : Bool, p = rail (v, s) := by
  rw [allMarks, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, occurs, fromPair⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at fromPair
    rcases fromPair with same | same
    · exact ⟨v, List.mem_toFinset.mp occurs, true, same⟩
    · exact ⟨v, List.mem_toFinset.mp occurs, false, same⟩
  · rintro ⟨v, occurs, s, rfl⟩
    refine ⟨v, List.mem_toFinset.mpr occurs, ?_⟩
    cases s <;> simp [rail]

def Consistent (f : CNF Nat) (selected : Finset Nat) : Prop :=
  ∀ v ∈ f.vars, ¬ (original v ∈ selected ∧ complement v ∈ selected)

def Feasible (f : CNF Nat) (eligible : Finset Nat) : Prop :=
  ∃ selected : Finset Nat, selected ⊆ eligible ∧ selected.Nonempty ∧
    Autarky (relaxedAutarky f) selected (fun _ => true) ∧ Consistent f selected

theorem feasible_mono {f : CNF Nat} {a b : Finset Nat} (allowed : a ⊆ b) :
    Feasible f a → Feasible f b := by
  rintro ⟨selected, subset, used, safe, consistent⟩
  exact ⟨selected, subset.trans allowed, used, safe, consistent⟩

theorem feasible_iff_autarky (f : CNF Nat) : Feasible f (allMarks f) ↔ NonemptyAutarky f := by
  rw [← encodeAutarky_correct]
  constructor
  · rintro ⟨selected, subset, ⟨p, hp⟩, safe, consistent⟩
    let value := fun n : Nat => decide (n ∈ selected)
    refine ⟨value, (encoded_eval f value).mpr ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨v, used, s, rfl⟩ := mem_allMarks.mp (subset hp)
      exact ⟨v, used, s, by simp [value, hp]⟩
    · intro v used both
      exact consistent v used (by simpa [value] using both)
    · intro c hc l hl s chosen
      obtain ⟨w, hw, hit⟩ := (relaxed_safe_iff f selected).mp safe c hc l hl s (by simpa [value] using chosen)
      exact ⟨w, hw, by simp [value, hit]⟩
  · rintro ⟨value, sat⟩
    obtain ⟨⟨v, used, s, chosen⟩, consistent, needed⟩ := (encoded_eval f value).mp sat
    let selected := (allMarks f).filter fun p => value p = true
    have inSet {p : Nat} : p ∈ selected ↔ p ∈ allMarks f ∧ value p = true := Finset.mem_filter
    have nonempty : selected.Nonempty :=
      ⟨rail (v, s), inSet.mpr ⟨mem_allMarks.mpr ⟨v, used, s, rfl⟩, chosen⟩⟩
    refine ⟨selected, fun _ h => (inSet.mp h).1, nonempty, (relaxed_safe_iff f selected).mpr ?_, ?_⟩
    · intro c hc l hl b marked
      obtain ⟨w, hw, good⟩ := needed c hc l hl b (inSet.mp marked).2
      have occurs : w.1 ∈ f.vars := CNF.mem_vars.mpr ⟨c, hc, w.2, hw⟩
      exact ⟨w, hw, inSet.mpr ⟨mem_allMarks.mpr ⟨w.1, occurs, w.2, rfl⟩, good⟩⟩
    · intro w occurs both
      exact consistent w occurs ⟨(inSet.mp both.1).2, (inSet.mp both.2).2⟩

def close (f : CNF Nat) (eligible : Finset Nat) : Finset Nat :=
  pruneRounds (relaxedAutarky f) (fun _ => true) eligible.card eligible

theorem close_subset (f : CNF Nat) (eligible : Finset Nat) : close f eligible ⊆ eligible :=
  rounds_subset _ _ _ _

theorem close_safe (f : CNF Nat) (eligible : Finset Nat) :
    Autarky (relaxedAutarky f) (close f eligible) (fun _ => true) := rounds_enough _ _ _ _ le_rfl

theorem close_greatest {f : CNF Nat} {eligible selected : Finset Nat}
    (safe : Autarky (relaxedAutarky f) selected (fun _ => true)) (subset : selected ⊆ eligible) :
    selected ⊆ close f eligible := rounds_preserve safe subset _

theorem feasible_close (f : CNF Nat) (eligible : Finset Nat) : Feasible f (close f eligible) ↔ Feasible f eligible := by
  refine ⟨feasible_mono (close_subset f eligible), ?_⟩
  rintro ⟨selected, sub, nonempty, safe, consistent⟩
  exact ⟨selected, close_greatest safe sub, nonempty, safe, consistent⟩

theorem close_mono {f : CNF Nat} {a b : Finset Nat} (subset : a ⊆ b) : close f a ⊆ close f b :=
  close_greatest (close_safe f a) ((close_subset f a).trans subset)

theorem close_idempotent (f : CNF Nat) (eligible : Finset Nat) :
    close f (close f eligible) = close f eligible :=
  Finset.Subset.antisymm (close_subset _ _) (close_greatest (close_safe _ _) (fun _ h => h))

theorem deletion_after_close (f : CNF Nat) (eligible : Finset Nat) (p : Nat) :
    close f ((close f eligible).erase p) = close f (eligible.erase p) := by
  apply Finset.Subset.antisymm
  · exact close_mono (Finset.erase_subset_erase _ (close_subset _ _))
  · apply close_greatest (close_safe _ _)
    intro x hx
    have below := close_subset f (eligible.erase p) hx
    have earlier := close_mono (f := f) (Finset.erase_subset p eligible) hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp below).1, earlier⟩

theorem conflict_split (f : CNF Nat) (eligible : Finset Nat) {v : Nat} (occurs : v ∈ f.vars) :
    Feasible f eligible ↔
      Feasible f ((close f eligible).erase (original v)) ∨
      Feasible f ((close f eligible).erase (complement v)) := by
  rw [← feasible_close f eligible]
  constructor
  · rintro ⟨selected, subset, nonempty, safe, consistent⟩
    have pack (p : Nat) (absent : p ∉ selected) : Feasible f ((close f eligible).erase p) :=
      ⟨selected, fun x hx => Finset.mem_erase.mpr ⟨fun same => absent (same ▸ hx), subset hx⟩,
        nonempty, safe, consistent⟩
    by_cases present : original v ∈ selected
    · exact Or.inr (pack _ (fun comp => consistent v occurs ⟨present, comp⟩))
    · exact Or.inl (pack _ present)
  · rintro (yes | yes)
    · exact feasible_mono (Finset.erase_subset _ _) yes
    · exact feasible_mono (Finset.erase_subset _ _) yes

/-- Branches can share a closure; containment also certifies one-sided reuse. -/
theorem dominated_branch (f : CNF Nat) (a b : Finset Nat) (sub : close f a ⊆ close f b) :
    (Feasible f a ∨ Feasible f b) ↔ Feasible f b := by
  constructor
  · rintro (left | right)
    · exact (feasible_close _ _).mp (feasible_mono sub ((feasible_close _ _).mpr left))
    · exact right
  · exact Or.inr

/-- If a sign dies in the closure where its opposite is forbidden, that sign
    can never occur in a consistent witness. -/
theorem witness_avoids_unsupported (f : CNF Nat) (eligible : Finset Nat) {v : Nat} (occurs : v ∈ f.vars)
    {selected : Finset Nat} (sub : selected ⊆ eligible)
    (safe : Autarky (relaxedAutarky f) selected (fun _ => true)) (consistent : Consistent f selected)
    (sign : Bool) (dead : rail (v, sign) ∉ close f (eligible.erase (rail (v, !sign)))) :
    rail (v, sign) ∉ selected := by
  intro marked
  have contrary : rail (v, !sign) ∉ selected := by
    intro other
    cases sign
    · exact consistent v occurs ⟨other, marked⟩
    · exact consistent v occurs ⟨marked, other⟩
  have inside : selected ⊆ eligible.erase (rail (v, !sign)) :=
    fun x hx => Finset.mem_erase.mpr ⟨fun same => contrary (same ▸ hx), sub hx⟩
  exact dead (close_greatest safe inside marked)

theorem delete_unsupported (f : CNF Nat) (eligible : Finset Nat) {v : Nat} (occurs : v ∈ f.vars)
    (sign : Bool) (dead : rail (v, sign) ∉ close f (eligible.erase (rail (v, !sign)))) :
    Feasible f eligible ↔ Feasible f (eligible.erase (rail (v, sign))) := by
  refine ⟨?_, feasible_mono (Finset.erase_subset _ _)⟩
  rintro ⟨selected, sub, nonempty, safe, consistent⟩
  have cannot := witness_avoids_unsupported f eligible occurs sub safe consistent sign dead
  exact ⟨selected, fun x hx => Finset.mem_erase.mpr ⟨fun same => cannot (same ▸ hx), sub hx⟩,
    nonempty, safe, consistent⟩

def conflicts (f : CNF Nat) (eligible : Finset Nat) : Finset Nat :=
  f.vars.toFinset.filter fun v => original v ∈ eligible ∧ complement v ∈ eligible

theorem mem_conflicts {f : CNF Nat} {eligible : Finset Nat} {v : Nat} :
    v ∈ conflicts f eligible ↔ v ∈ f.vars ∧ original v ∈ eligible ∧ complement v ∈ eligible := by
  simp [conflicts]

theorem conflicts_mono (f : CNF Nat) {a b : Finset Nat} (sub : a ⊆ b) : conflicts f a ⊆ conflicts f b := by
  intro v hv
  obtain ⟨used, orig, comp⟩ := mem_conflicts.mp hv
  exact mem_conflicts.mpr ⟨used, sub orig, sub comp⟩

theorem conflicts_decrease (f : CNF Nat) {eligible : Finset Nat} {v p : Nat}
    (present : v ∈ conflicts f eligible) (sign : p = original v ∨ p = complement v) :
    (conflicts f (eligible.erase p)).card < (conflicts f eligible).card := by
  have sub : conflicts f (eligible.erase p) ⊆ (conflicts f eligible).erase v := by
    intro w hw
    have inOld := conflicts_mono f (Finset.erase_subset p eligible) hw
    refine Finset.mem_erase.mpr ⟨?_, inOld⟩
    rintro rfl
    have both := (mem_conflicts.mp hw).2
    rcases sign with rfl | rfl
    · exact (Finset.mem_erase.mp both.1).1 rfl
    · exact (Finset.mem_erase.mp both.2).1 rfl
  have bound := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem present] at bound
  have positive := Finset.card_pos.mpr ⟨v, present⟩
  omega

def pickConflict (f : CNF Nat) (eligible : Finset Nat) : Option Nat :=
  f.vars.find? fun v => decide (original v ∈ eligible ∧ complement v ∈ eligible)

theorem pick_mem {f : CNF Nat} {eligible : Finset Nat} {v : Nat}
    (picked : pickConflict f eligible = some v) : v ∈ conflicts f eligible := by
  have test := List.find?_some (p := fun w : Nat => decide (original w ∈ eligible ∧ complement w ∈ eligible)) picked
  exact mem_conflicts.mpr ⟨List.mem_of_find?_eq_some picked, of_decide_eq_true test⟩

theorem pick_none_iff (f : CNF Nat) (eligible : Finset Nat) :
    pickConflict f eligible = none ↔ Consistent f eligible := by
  rw [pickConflict, List.find?_eq_none]
  simp only [Consistent, decide_eq_true_eq]

/-- The Boolean answer and the number of nodes in the unshared evaluation. -/
def search (f : CNF Nat) : Nat → Finset Nat → Bool × Nat
  | 0, _ => (false, 0)
  | budget + 1, eligible =>
    let closed := close f eligible
    if closed.Nonempty then
      match pickConflict f closed with
      | none => (true, 1)
      | some v =>
        let left := search f budget (closed.erase (original v))
        let right := search f budget (closed.erase (complement v))
        (left.1 || right.1, 1 + left.2 + right.2)
    else (false, 1)

theorem search_depends_on_close (f : CNF Nat) (budget : Nat) {a b : Finset Nat}
    (equal : close f a = close f b) : search f budget a = search f budget b := by
  cases budget with
  | zero => rfl
  | succ _ => simp only [search, equal]

theorem search_correct (f : CNF Nat) (budget : Nat) (eligible : Finset Nat)
    (enough : (conflicts f eligible).card < budget) :
    (search f budget eligible).1 = true ↔ Feasible f eligible := by
  induction budget generalizing eligible with
  | zero => omega
  | succ budget ih =>
    by_cases used : (close f eligible).Nonempty
    · cases found : pickConflict f (close f eligible) with
      | none =>
        have yes : Feasible f (close f eligible) :=
          ⟨close f eligible, fun _ h => h, used, close_safe _ _, (pick_none_iff _ _).mp found⟩
        simp [search, used, found, (feasible_close _ _).mp yes]
      | some v =>
        have active := pick_mem found
        have le := Finset.card_le_card (conflicts_mono f (close_subset f eligible))
        have left := conflicts_decrease f active (Or.inl rfl :
          original v = original v ∨ original v = complement v)
        have right := conflicts_decrease f active (Or.inr rfl :
          complement v = original v ∨ complement v = complement v)
        simp only [search, used, ite_true, found, Bool.or_eq_true]
        rw [ih ((close f eligible).erase (original v)) (by omega),
          ih ((close f eligible).erase (complement v)) (by omega)]
        exact (conflict_split f eligible (mem_conflicts.mp active).1).symm
    · have no : ¬Feasible f eligible := by
        intro yes
        obtain ⟨_, sub, ⟨p, hp⟩, _, _⟩ := (feasible_close _ _).mpr yes
        exact used ⟨p, sub hp⟩
      simp [search, used, no]

theorem search_nodes (f : CNF Nat) (budget : Nat) (eligible : Finset Nat) :
    (search f budget eligible).2 + 1 ≤ 2 ^ budget := by
  induction budget generalizing eligible with
  | zero => simp [search]
  | succ budget ih =>
    have positive := Nat.two_pow_pos budget
    rw [Nat.pow_succ]
    by_cases used : (close f eligible).Nonempty
    · cases found : pickConflict f (close f eligible) with
      | none => simp [search, used, found]; omega
      | some v =>
        have left := ih ((close f eligible).erase (original v))
        have right := ih ((close f eligible).erase (complement v))
        simp only [search, used, ite_true, found]
        omega
    · simp [search, used]; omega

/-- Explore equal sibling closures only once. The count is recursive nodes,
    separate from the closures checked to compare siblings. -/
def searchShared (f : CNF Nat) : Nat → Finset Nat → Bool × Nat
  | 0, _ => (false, 0)
  | budget + 1, eligible =>
    let closed := close f eligible
    if closed.Nonempty then
      match pickConflict f closed with
      | none => (true, 1)
      | some v =>
        let a := closed.erase (original v)
        let b := closed.erase (complement v)
        let left := searchShared f budget a
        if close f a = close f b then (left.1, 1 + left.2)
        else
          let right := searchShared f budget b
          (left.1 || right.1, 1 + left.2 + right.2)
    else (false, 1)

theorem shared_depends_on_close (f : CNF Nat) (budget : Nat) {a b : Finset Nat}
    (equal : close f a = close f b) : searchShared f budget a = searchShared f budget b := by
  cases budget with
  | zero => rfl
  | succ _ => simp only [searchShared, equal]

theorem shared_answer (f : CNF Nat) (budget : Nat) (eligible : Finset Nat) :
    (searchShared f budget eligible).1 = (search f budget eligible).1 := by
  induction budget generalizing eligible with
  | zero => rfl
  | succ budget ih =>
    by_cases used : (close f eligible).Nonempty
    · cases found : pickConflict f (close f eligible) with
      | none => simp [searchShared, search, used, found]
      | some v =>
        let a := (close f eligible).erase (original v)
        let b := (close f eligible).erase (complement v)
        simp only [searchShared, search, used, ite_true, found]
        change (if close f a = close f b then ((searchShared f budget a).1, 1 + (searchShared f budget a).2)
          else ((searchShared f budget a).1 || (searchShared f budget b).1,
            1 + (searchShared f budget a).2 + (searchShared f budget b).2)).1 =
          ((search f budget a).1 || (search f budget b).1)
        by_cases equal : close f a = close f b
        · have same := search_depends_on_close f budget equal
          rw [ite_eq_left equal]
          change (searchShared f budget a).1 = _
          rw [ih a, same, Bool.or_self]
        · rw [ite_eq_right equal]
          change ((searchShared f budget a).1 || (searchShared f budget b).1) = _
          rw [ih a, ih b]
    · simp [searchShared, search, used]

def decideAutarky (f : CNF Nat) : Bool := (search f ((conflicts f (allMarks f)).card + 1) (allMarks f)).1

theorem decideAutarky_correct (f : CNF Nat) : decideAutarky f = true ↔ NonemptyAutarky f :=
  (search_correct f _ _ (by omega)).trans (feasible_iff_autarky f)

def decideThreeSAT (f : CNF Nat) : Bool := decideAutarky (saturateThreeSAT f)

theorem decideThreeSAT_correct (f : CNF Nat) : decideThreeSAT f = true ↔ f ∈ ThreeSAT := by
  have width : ∀ c ∈ saturateThreeSAT f, c.length ≤ 3 :=
    saturate_width _ (fun c hc => ((SupportBlindReduction.reduceThreeSAT_shape f).1 c hc).1.le)
  rw [decideThreeSAT, decideAutarky_correct, ← saturateThreeSAT_correct f]
  exact (and_iff_right width).symm

def decideThreeSATShared (f : CNF Nat) : Bool :=
  let source := saturateThreeSAT f
  let eligible := allMarks source
  (searchShared source ((conflicts source eligible).card + 1) eligible).1

theorem decideThreeSATShared_correct (f : CNF Nat) : decideThreeSATShared f = true ↔ f ∈ ThreeSAT := by
  unfold decideThreeSATShared
  rw [shared_answer]
  exact decideThreeSAT_correct f

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.feasible_iff_autarky
#print axioms AutarkyConflictSearch.deletion_after_close
#print axioms AutarkyConflictSearch.conflict_split
#print axioms AutarkyConflictSearch.delete_unsupported
#print axioms AutarkyConflictSearch.search_correct
#print axioms AutarkyConflictSearch.search_nodes
#print axioms AutarkyConflictSearch.decideThreeSAT_correct
#print axioms AutarkyConflictSearch.decideThreeSATShared_correct
