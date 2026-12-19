import AutarkyProbeMemo
import SharedResidualTrace

/-! A small contradictory core can keep early polarity choices probe-stable. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib.Logic.PL Finset

private def earlyRows (n : Nat) : CNF Nat :=
  [(n, true)] :: (List.range n).map (fun v => [(v, true), (n, true)])

private def coreRow (n : Nat) (s t : Bool) : Clause Nat :=
  [(n + 1, s), (n + 2, t)]

private def coreRows (n : Nat) : CNF Nat :=
  [coreRow n true true, coreRow n true false, coreRow n false true, coreRow n false false]

private def bridgeRows (n v : Nat) : CNF Nat :=
  [[(v, true), (n + 1, true), (n + 2, true)], [(v, false), (n + 1, true), (n + 2, true)]]

def bufferedFamily (n : Nat) : CNF Nat :=
  (earlyRows n ++ coreRows n) ++ (List.range (n + 1)).flatMap (bridgeRows n)

private theorem unit_row (n : Nat) : [(n, true)] ∈ bufferedFamily n :=
  List.mem_append_left _ (List.mem_append_left _ (by simp [earlyRows]))

private theorem core_row (n : Nat) (s t : Bool) : coreRow n s t ∈ bufferedFamily n := by
  apply List.mem_append_left
  apply List.mem_append_right
  cases s <;> cases t <;> simp [coreRows]

private theorem bridge_row (n : Nat) {v : Nat} (bound : v ≤ n) (s : Bool) :
    [(v, s), (n + 1, true), (n + 2, true)] ∈ bufferedFamily n := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr (by omega), by cases s <;> simp [bridgeRows]⟩

private theorem buffered_var_iff (n v : Nat) : v ∈ (bufferedFamily n).vars ↔ v < n + 3 := by
  constructor
  · intro occurs
    obtain ⟨c, row, s, literal⟩ := CNF.mem_vars.mp occurs
    rcases List.mem_append.mp row with front | linked
    · rcases List.mem_append.mp front with earlier | central
      · rcases List.mem_cons.mp earlier with rfl | following
        · simp at literal
          omega
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp following
          have bound := List.mem_range.mp hw
          simp at literal
          omega
      · simp only [coreRows, List.mem_cons, List.not_mem_nil, or_false] at central
        rcases central with rfl | rfl | rfl | rfl <;> simp [coreRow] at literal <;> omega
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp linked
      have bound := List.mem_range.mp hw
      simp only [bridgeRows, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp at literal <;> omega
  · intro bound
    by_cases earlier : v ≤ n
    · exact CNF.mem_vars.mpr ⟨_, bridge_row n earlier true, true, by simp⟩
    · have central : v = n + 1 ∨ v = n + 2 := by omega
      exact CNF.mem_vars.mpr ⟨_, core_row n true true, true, by simpa [coreRow] using central⟩

private theorem rail_eq {v w : Nat} {s t : Bool} : rail (v, s) = rail (w, t) ↔ v = w ∧ s = t := by
  cases s <;> cases t <;> simp [rail, original, complement] <;> omega

private def configured (n k : Nat) (bits : Nat → Bool) : Finset Nat :=
  ((allMarks (bufferedFamily n)).erase (rail (n, false))).filter
    fun p => ∀ v ∈ List.range k, p ≠ rail (v, !(bits v))

private theorem configured_mem (n k : Nat) (bits : Nat → Bool) (v : Nat) (s : Bool) :
    rail (v, s) ∈ configured n k bits ↔ v < n + 3 ∧ (v = n → s = true) ∧ (v < k → s = bits v) := by
  have allowed : rail (v, s) ∈ allMarks (bufferedFamily n) ↔ v < n + 3 := by
    rw [mem_allMarks]
    constructor
    · rintro ⟨w, hw, t, same⟩
      simpa only [(rail_eq.mp same).1] using (buffered_var_iff n w).mp hw
    · intro bound
      exact ⟨v, (buffered_var_iff n v).mpr bound, s, rfl⟩
  simp only [configured, Finset.mem_filter, Finset.mem_erase, allowed, List.mem_range]
  constructor
  · rintro ⟨⟨notAnchor, bound⟩, earlier⟩
    refine ⟨bound, ?_, ?_⟩
    · intro same
      cases s
      · exact (notAnchor (rail_eq.mpr ⟨same, rfl⟩)).elim
      · rfl
    · intro h
      have other : s ≠ !(bits v) := fun eq => earlier v h (rail_eq.mpr ⟨rfl, eq⟩)
      cases hv : bits v <;> cases s <;> simp_all
  · rintro ⟨bound, anchor, earlier⟩
    refine ⟨⟨?_, bound⟩, ?_⟩
    · intro eq
      obtain ⟨same, hs⟩ := rail_eq.mp eq
      simp [anchor same] at hs
    · intro w hw h
      rcases rail_eq.mp h with ⟨rfl, hs⟩
      have same := earlier hw
      cases hv : bits v <;> simp_all

private theorem configured_step (n k : Nat) (bits : Nat → Bool) :
    (configured n k bits).erase (rail (k, !(bits k))) = configured n (k + 1) bits := by
  ext p
  simp only [configured, Finset.mem_filter, Finset.mem_erase, List.mem_range]
  constructor
  · rintro ⟨now, allowed, earlier⟩
    refine ⟨allowed, fun v hv => ?_⟩
    by_cases h : v < k
    · exact earlier v h
    · have same : v = k := by omega
      exact same.symm ▸ now
  · rintro ⟨allowed, every⟩
    exact ⟨every k (by omega), allowed, fun v hv => every v (by omega)⟩

private theorem covered (n : Nat) (selected : Finset Nat) (anchor : rail (n, true) ∈ selected)
    (hub : (∀ s : Bool, rail (n + 1, s) ∈ selected) ∨ (∀ s : Bool, rail (n + 2, s) ∈ selected)) :
    ∀ c ∈ bufferedFamily n, ∃ l ∈ c, rail l ∈ selected := by
  intro c hc
  rcases List.mem_append.mp hc with front | late
  · rcases List.mem_append.mp front with early | central
    · rcases List.mem_cons.mp early with rfl | following
      · exact ⟨_, by simp, anchor⟩
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp following
        exact ⟨_, by simp, anchor⟩
    · have get (a b : Bool) : ∃ l ∈ coreRow n a b, rail l ∈ selected := by
        rcases hub with left | right
        · exact ⟨(n + 1, a), by simp [coreRow], left a⟩
        · exact ⟨(n + 2, b), by simp [coreRow], right b⟩
      simp only [coreRows, List.mem_cons, List.not_mem_nil, or_false] at central
      rcases central with rfl | rfl | rfl | rfl <;> apply get
  · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp late
    have get (s : Bool) :
        ∃ l ∈ [(v, s), (n + 1, true), (n + 2, true)], rail l ∈ selected := by
      rcases hub with left | right
      · exact ⟨(n + 1, true), by simp, left true⟩
      · exact ⟨(n + 2, true), by simp, right true⟩
    simp only [bridgeRows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> apply get

private theorem close_of_cover (f : CNF Nat) (marks : Finset Nat)
    (cover : ∀ c ∈ f, ∃ l ∈ c, rail l ∈ marks) : close f marks = marks := by
  apply Finset.Subset.antisymm (close_subset _ _)
  apply close_greatest ((relaxed_safe_iff _ _).mpr ?_) (fun _ h => h)
  intro c hc _ _ _ _
  exact cover c hc

private theorem configured_anchor (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    rail (n, true) ∈ configured n k bits :=
  (configured_mem n k bits _ _).mpr ⟨by omega, fun _ => rfl, fun h => (show False by omega).elim⟩

private theorem configured_hub (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n)
    {v : Nat} (hub : v = n + 1 ∨ v = n + 2) (s : Bool) : rail (v, s) ∈ configured n k bits :=
  (configured_mem n k bits _ _).mpr ⟨by omega, fun h => (show False by omega).elim,
    fun h => (show False by omega).elim⟩

private theorem configured_closed (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    close (bufferedFamily n) (configured n k bits) = configured n k bits :=
  close_of_cover _ _ (covered n _ (configured_anchor n k bits cap)
    (Or.inl (configured_hub n k bits cap (Or.inl rfl))))

private theorem configured_stable (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    (probeRound (bufferedFamily n) (configured n k bits)).1 = configured n k bits := by
  apply fixed_of_supported _ _ (configured_closed n k bits cap)
  intro v hv s
  obtain ⟨_, pos, neg⟩ := mem_conflicts.mp hv
  have other := ((configured_mem n k bits v false).mp neg).2.1
  have notAnchor : n ≠ v := fun h => Bool.false_ne_true (other h.symm)
  let smaller := (configured n k bits).erase (rail (v, !s))
  have retained {w : Nat} (neq : w ≠ v) {t : Bool} (used : rail (w, t) ∈ configured n k bits) :
      rail (w, t) ∈ smaller := Finset.mem_erase.mpr ⟨fun h => neq (rail_eq.mp h).1, used⟩
  have anchor := retained notAnchor (configured_anchor n k bits cap)
  have hub : (∀ t : Bool, rail (n + 1, t) ∈ smaller) ∨ (∀ t : Bool, rail (n + 2, t) ∈ smaller) := by
    by_cases same : n + 1 = v
    · exact Or.inr (fun t => retained (w := n + 2) (by omega) (configured_hub n k bits cap (Or.inr rfl) t))
    · exact Or.inl (fun t => retained same (configured_hub n k bits cap (Or.inl rfl) t))
  change rail (v, s) ∈ close (bufferedFamily n) smaller
  rw [close_of_cover _ _ (covered n _ anchor hub)]
  refine Finset.mem_erase.mpr ⟨?_, ?_⟩
  · intro same
    have hs := (rail_eq.mp same).2
    cases s <;> simp at hs
  · cases s
    · exact neg
    · exact pos

private theorem configured_ready (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    prepare (bufferedFamily n) (configured n k bits) = configured n k bits :=
  prepare_of_fixed _ _ (configured_stable n k bits cap)

private theorem anchor_false_unsupported (n : Nat) (allowed : Finset Nat) :
    rail (n, false) ∉ close (bufferedFamily n) (allowed.erase (rail (n, true))) := by
  intro present
  obtain ⟨l, hl, hit⟩ := (relaxed_safe_iff _ _).mp (close_safe (bufferedFamily n) _) _
    (unit_row n) (n, true) (by simp) false present
  rcases List.mem_singleton.mp hl with rfl
  exact (Finset.mem_erase.mp (close_subset _ _ hit)).1 rfl

private theorem fixed_below_configured (n : Nat) (bits : Nat → Bool) (prepared : Finset Nat)
    (stable : (probeRound (bufferedFamily n) prepared).1 = prepared)
    (below : prepared ⊆ allMarks (bufferedFamily n)) : prepared ⊆ configured n 0 bits := by
  let f := bufferedFamily n
  intro p hp
  obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp (below hp)
  apply (configured_mem n 0 bits v s).mpr
  refine ⟨(buffered_var_iff n v).mp occurs, ?_, fun h => (Nat.not_lt_zero _ h).elim⟩
  intro eq
  subst v
  cases s
  · exact (fixed_excludes f prepared stable occurs false (anchor_false_unsupported n prepared) hp).elim
  · rfl

private theorem configured_root (n : Nat) (bits : Nat → Bool) :
    prepare (bufferedFamily n) (allMarks (bufferedFamily n)) = configured n 0 bits := by
  let f := bufferedFamily n
  apply Finset.Subset.antisymm
  · exact fixed_below_configured n bits _ (prepare_fixed f _) (prepare_subset f _)
  · apply prepare_greatest f (configured_stable n 0 bits (Nat.zero_le _))
    intro p hp
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2

private theorem vars_append (a b : CNF Nat) : CNF.vars (a ++ b) = a.vars ++ b.vars := by
  simp [CNF.vars]

private theorem early_vars (n : Nat) :
    (earlyRows n).vars = n :: (List.range n).flatMap (fun v => [v, n]) := by
  have map_vars (xs : List Nat) :
      CNF.vars (xs.map fun v => [(v, true), (n, true)]) = xs.flatMap (fun v => [v, n]) := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      change v :: n :: CNF.vars (vs.map fun w => [(w, true), (n, true)]) = _
      simp [ih]
  change n :: CNF.vars ((List.range n).map fun v => [(v, true), (n, true)]) = _
  rw [map_vars]

private theorem range_find {p : Nat → Bool} {length k : Nat} (bound : k < length) (yes : p k = true)
    (prior : ∀ w < k, p w = false) : (List.range length).find? p = some k := by
  induction length with
  | zero => omega
  | succ length ih =>
    rw [List.range_succ, List.find?_append]
    by_cases earlier : k < length
    · simp [ih earlier]
    · have same : k = length := by omega
      subst k
      have no : (List.range length).find? p = none := by
        rw [List.find?_eq_none]
        intro w hw
        simp [prior w (List.mem_range.mp hw)]
      simp [no, yes]

private theorem configured_pick (n k : Nat) (bits : Nat → Bool) (bound : k < n) :
    pickConflict (bufferedFamily n) (configured n k bits) = some k := by
  let test := fun w => decide (original w ∈ configured n k bits ∧ complement w ∈ configured n k bits)
  have yes : test k = true := by
    have both (s : Bool) : rail (k, s) ∈ configured n k bits :=
      (configured_mem n k bits k s).mpr ⟨by omega, fun h => (show False by omega).elim,
        fun h => (Nat.lt_irrefl k h).elim⟩
    exact decide_eq_true ⟨both true, both false⟩
  have prior (w : Nat) (early : w < k) : test w = false := by
    apply decide_eq_false_iff_not.mpr
    rintro ⟨pos, neg⟩
    have a := ((configured_mem n k bits w true).mp pos).2.2 early
    have b := ((configured_mem n k bits w false).mp neg).2.2 early
    exact (by decide : true ≠ false) (a.trans b.symm)
  have anchor : test n = false := by
    apply decide_eq_false_iff_not.mpr
    rintro ⟨_, neg⟩
    exact Bool.false_ne_true (((configured_mem n k bits n false).mp neg).2.1 rfl)
  have scan (xs : List Nat) : (xs.flatMap fun v => [v, n]).find? test = xs.find? test := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      change (v :: n :: vs.flatMap (fun w => [w, n])).find? test = (v :: vs).find? test
      simp [List.find?_cons, anchor, ih]
  change (bufferedFamily n).vars.find? test = _
  rw [bufferedFamily, vars_append, vars_append, early_vars, List.find?_append, List.find?_append]
  simp [anchor, scan, range_find bound yes prior]

private theorem configured_path (n k : Nat) (bits : Nat → Bool) (bound : k ≤ n) :
    Reached (probeMemoStep (bufferedFamily n)) (prepare (bufferedFamily n) (allMarks (bufferedFamily n)))
      (configured n k bits) := by
  induction k with
  | zero =>
    rw [configured_root n bits]
    exact .initial
  | succ k ih =>
    have early : k < n := by omega
    let f := bufferedFamily n
    let current := configured n k bits
    have used : current.Nonempty := ⟨rail (n, true), configured_anchor n k bits early.le⟩
    have raw : memoStep f current =
        .branch [close f (current.erase (original k)), close f (current.erase (complement k))] := by
      have closed : close f current = current := configured_closed n k bits early.le
      have pick : pickConflict f current = some k := configured_pick n k bits early
      simp only [memoStep, closed, used, ite_true, pick]
    have step : probeMemoStep f current =
        .branch ([close f (current.erase (original k)), close f (current.erase (complement k))].map
          (prepare f)) := by
      rw [probeMemoStep_eq, show prepare f current = current from configured_ready n k bits early.le, raw]
    apply Reached.child (ih early.le) step
    have next := congrArg (fun marks => prepare f (close f marks)) (configured_step n k bits)
    have closed : close f (configured n (k + 1) bits) = configured n (k + 1) bits :=
      configured_closed n (k + 1) bits bound
    have ready : prepare f (configured n (k + 1) bits) = configured n (k + 1) bits :=
      configured_ready n (k + 1) bits bound
    change prepare f (close f (current.erase (rail (k, !(bits k))))) =
      prepare f (close f (configured n (k + 1) bits)) at next
    rw [closed, ready] at next
    cases h : bits k <;> simp [h, rail] at next <;> simp [next]

private theorem no_autarky (n : Nat) : ¬ NonemptyAutarky (bufferedFamily n) := by
  rintro ⟨selected, values, sub, ⟨v, used⟩, safe⟩
  let a := n + 1
  let b := n + 2
  have noHubs (touched : a ∈ selected ∨ b ∈ selected) : False := by
    have hit : ∃ l ∈ coreRow n (!(values a)) (!(values b)), l.1 ∈ selected := by
      rcases touched with left | right
      · exact ⟨(a, !(values a)), by simp [a, b, coreRow], left⟩
      · exact ⟨(b, !(values b)), by simp [a, b, coreRow], right⟩
    obtain ⟨l, hl, _, good⟩ := safe _ (core_row n _ _) hit
    change l ∈ [(a, !(values a)), (b, !(values b))] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · cases h : values a <;> simp [h] at good
    · cases h : values b <;> simp [h] at good
  have bound := (buffered_var_iff n v).mp (List.mem_toFinset.mp (sub used))
  by_cases earlier : v ≤ n
  · obtain ⟨l, hl, picked, good⟩ := safe _ (bridge_row n earlier (!(values v)))
      ⟨(v, !(values v)), by simp, used⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · cases h : values v <;> simp [h] at good
    · exact noHubs (Or.inl picked)
    · exact noHubs (Or.inr picked)
  · have hub : v = a ∨ v = b := by dsimp [a, b]; omega
    rcases hub with rfl | rfl
    · exact noHubs (Or.inl used)
    · exact noHubs (Or.inr used)

theorem bufferedFamily_size (n : Nat) : (bufferedFamily n).length = 3 * n + 7 := by
  have links (xs : List Nat) : (xs.flatMap (bridgeRows n)).length = 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons v rest ih => simp [bridgeRows, ih, Nat.mul_succ]
  simp [bufferedFamily, earlyRows, coreRows, links]
  omega

theorem bufferedFamily_width (n : Nat) : ∀ c ∈ bufferedFamily n, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with front | late
  · rcases List.mem_append.mp front with early | center
    · rcases List.mem_cons.mp early with rfl | following
      · simp
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp following
        simp
    · simp only [coreRows, List.mem_cons, List.not_mem_nil, or_false] at center
      rcases center with rfl | rfl | rfl | rfl <;> simp [coreRow]
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp late
    simp only [bridgeRows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp

private def extendBits {n : Nat} (choice : Fin n → Bool) (v : Nat) : Bool :=
  if inside : v < n then choice ⟨v, inside⟩ else false

private theorem final_marks_injective (n : Nat) :
    Function.Injective (fun choice : Fin n → Bool => configured n n (extendBits choice)) := by
  intro x y same
  change configured n n (extendBits x) = configured n n (extendBits y) at same
  funext i
  have early := i.isLt
  have mark : rail (i.val, x i) ∈ configured n n (extendBits x) :=
    (configured_mem n n (extendBits x) _ _).mpr ⟨by omega, fun h => (show False by omega).elim,
      fun _ => by simp [extendBits, early]⟩
  rw [same] at mark
  have matched := ((configured_mem n n (extendBits y) _ _).mp mark).2.2 early
  simpa [extendBits, early] using matched

theorem bufferedFamily_keys_lower_of_step_agreement (n budget : Nat)
    (reduce : Finset Nat → Action (Finset Nat))
    (agrees : ∀ q ⊆ allMarks (bufferedFamily n), reduce q = probeMemoStep (bufferedFamily n) q)
    (rejected : explore reduce budget []
      [prepare (bufferedFamily n) (allMarks (bufferedFamily n))] = some false) :
    2 ^ n ≤ (callTrace reduce budget []
      [prepare (bufferedFamily n) (allMarks (bufferedFamily n))]).length := by
  let f := bufferedFamily n
  let root := prepare f (allMarks f)
  have transport {q : Finset Nat} (path : Reached (probeMemoStep f) root q) :
      Reached reduce root q ∧ q ⊆ allMarks f := by
    induction path with
    | initial => exact ⟨.initial, prepare_subset _ _⟩
    | @child p q children path step member ih =>
      exact ⟨Reached.child ih.1 ((agrees _ ih.2).trans step) member,
        (probeChild_subset step member).trans ih.2⟩
  let trace := callTrace reduce budget [] [root]
  let encode (choice : Fin n → Bool) : ↑trace.toFinset :=
    ⟨configured n n (extendBits choice), List.mem_toFinset.mpr
      (reached_mem_rejected rejected (transport (configured_path n n (extendBits choice) le_rfl)).1)⟩
  have injective : Function.Injective encode := fun _ _ equal => final_marks_injective n (congrArg Subtype.val equal)
  have bound : Fintype.card (↑trace.toFinset) ≤ trace.length := by
    rw [Fintype.card_coe]
    exact List.toFinset_card_le trace
  simpa [Fintype.card_fun] using (Fintype.card_le_of_injective encode injective).trans bound

theorem bufferedFamily_keys_lower (n budget : Nat)
    (rejected : explore (probeMemoStep (bufferedFamily n)) budget []
      [prepare (bufferedFamily n) (allMarks (bufferedFamily n))] = some false) :
    2 ^ n ≤ (callTrace (probeMemoStep (bufferedFamily n)) budget []
      [prepare (bufferedFamily n) (allMarks (bufferedFamily n))]).length :=
  bufferedFamily_keys_lower_of_step_agreement n budget _ (fun _ _ => rfl) rejected

theorem bufferedFamily_core_row (n : Nat) (s t : Bool) :
    [(n + 1, s), (n + 2, t)] ∈ bufferedFamily n := core_row n s t

theorem bufferedFamily_bridge_row (n : Nat) {v : Nat} (bound : v ≤ n) (s : Bool) :
    [(v, s), (n + 1, true), (n + 2, true)] ∈ bufferedFamily n := bridge_row n bound s

theorem bufferedFamily_occurs (n v : Nat) : v ∈ (bufferedFamily n).vars ↔ v < n + 3 :=
  buffered_var_iff n v

theorem bufferedFamily_prepared_nonempty (n : Nat) :
    (prepare (bufferedFamily n) (allMarks (bufferedFamily n))).Nonempty := by
  rw [configured_root n (fun _ => false)]
  exact ⟨_, configured_anchor n 0 _ (Nat.zero_le _)⟩

theorem bufferedFamily_no_autarky (n : Nat) : ¬ NonemptyAutarky (bufferedFamily n) := no_autarky n

theorem bufferedFamily_anchor_row (n : Nat) : [(n, true)] ∈ bufferedFamily n := unit_row n

theorem bufferedFamily_rows_hit (n : Nat) (selected : Finset Nat) (anchor : rail (n, true) ∈ selected)
    (core : (∀ s : Bool, rail (n + 1, s) ∈ selected) ∨ (∀ s : Bool, rail (n + 2, s) ∈ selected)) :
    ∀ c ∈ bufferedFamily n, ∃ lit ∈ c, rail lit ∈ selected := covered n selected anchor core

theorem bufferedFamily_row_of_prefix_literal {n v : Nat} (early : v < n) {c : Clause Nat}
    (hc : c ∈ bufferedFamily n) {s : Bool} (literal : (v, s) ∈ c) :
    (s = true ∧ c = [(v, true), (n, true)]) ∨ c = [(v, s), (n + 1, true), (n + 2, true)] := by
  rcases List.mem_append.mp hc with front | late
  · rcases List.mem_append.mp front with earlier | central
    · rcases List.mem_cons.mp earlier with rfl | later
      · simp at literal
        omega
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp later
        simp at literal
        rcases literal with ⟨rfl, rfl⟩ | ⟨same, _⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · omega
    · simp only [coreRows, List.mem_cons, List.not_mem_nil, or_false] at central
      rcases central with rfl | rfl | rfl | rfl <;> simp [coreRow] at literal <;> omega
  · obtain ⟨w, _, belongs⟩ := List.mem_flatMap.mp late
    simp only [bridgeRows, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | rfl <;> simp at literal <;>
      rcases literal with ⟨rfl, rfl⟩ | ⟨same, _⟩ | ⟨same, _⟩ <;> first | exact Or.inr rfl | omega

abbrev bufferedPrefixMarks := configured

theorem mem_bufferedPrefixMarks (n k : Nat) (bits : Nat → Bool) (v : Nat) (s : Bool) :
    rail (v, s) ∈ bufferedPrefixMarks n k bits ↔ v < n + 3 ∧ (v = n → s = true) ∧ (v < k → s = bits v) :=
  configured_mem n k bits v s

theorem bufferedPrefixMarks_subset (n k : Nat) (bits : Nat → Bool) :
    bufferedPrefixMarks n k bits ⊆ allMarks (bufferedFamily n) := by
  intro p hp
  exact (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2

theorem bufferedPrefixMarks_root (n : Nat) (bits : Nat → Bool) :
    prepare (bufferedFamily n) (allMarks (bufferedFamily n)) = bufferedPrefixMarks n 0 bits :=
  configured_root n bits

theorem bufferedPrefixMarks_closed (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    close (bufferedFamily n) (bufferedPrefixMarks n k bits) = bufferedPrefixMarks n k bits :=
  configured_closed n k bits cap

theorem bufferedPrefixMarks_prepared (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    prepare (bufferedFamily n) (bufferedPrefixMarks n k bits) = bufferedPrefixMarks n k bits :=
  configured_ready n k bits cap

theorem bufferedPrefixMarks_pick (n k : Nat) (bits : Nat → Bool) (early : k < n) :
    pickConflict (bufferedFamily n) (bufferedPrefixMarks n k bits) = some k :=
  configured_pick n k bits early

theorem bufferedPrefixMarks_erase (n k : Nat) (bits : Nat → Bool) (s : Bool) :
    (bufferedPrefixMarks n k bits).erase (rail (k, !s)) =
      bufferedPrefixMarks n (k + 1) (Function.update bits k s) := by
  have same : configured n k (Function.update bits k s) = configured n k bits := by
    ext p
    simp only [configured, Finset.mem_filter, List.mem_range]
    exact and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun hw => by
      rw [Function.update_of_ne (by omega : w ≠ k)]
  simpa only [Function.update_self, same] using configured_step n k (Function.update bits k s)

theorem bufferedPrefixMarks_fork (n k : Nat) (bits : Nat → Bool) (early : k < n) :
    probeMemoStep (bufferedFamily n) (bufferedPrefixMarks n k bits) =
      .branch [bufferedPrefixMarks n (k + 1) (Function.update bits k false),
        bufferedPrefixMarks n (k + 1) (Function.update bits k true)] := by
  let f := bufferedFamily n
  let current := configured n k bits
  have used : current.Nonempty := ⟨_, configured_anchor n k bits early.le⟩
  have closed : close f current = current := configured_closed n k bits early.le
  have pick : pickConflict f current = some k := configured_pick n k bits early
  have raw : memoStep f current =
      .branch [close f (current.erase (original k)), close f (current.erase (complement k))] := by
    simp only [memoStep, closed, used, ite_true, pick]
  have cooked (s : Bool) :
      prepare f (close f (current.erase (rail (k, !s)))) =
        configured n (k + 1) (Function.update bits k s) := by
    have erase : current.erase (rail (k, !s)) = configured n (k + 1) (Function.update bits k s) :=
      bufferedPrefixMarks_erase n k bits s
    rw [erase, configured_closed n (k + 1) _ early, configured_ready n (k + 1) _ early]
  change probeMemoStep f current = _
  rw [probeMemoStep_eq, show prepare f current = current from configured_ready n k bits early.le, raw]
  have left : prepare f (close f (current.erase (original k))) =
      configured n (k + 1) (Function.update bits k false) := cooked false
  have right : prepare f (close f (current.erase (complement k))) =
      configured n (k + 1) (Function.update bits k true) := cooked true
  simp only [List.map_cons, List.map_nil, left, right]

theorem bufferedFamily_rejects (n : Nat) : probeMemoAutarky (bufferedFamily n) = some false := by
  obtain ⟨answer, ran, correct⟩ := probeMemoAutarky_correct (bufferedFamily n)
  cases answer
  · exact ran
  · exact (no_autarky n (correct.mp rfl)).elim

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.bufferedFamily_size
#print axioms AutarkyConflictSearch.bufferedFamily_keys_lower
#print axioms AutarkyConflictSearch.bufferedFamily_rejects
