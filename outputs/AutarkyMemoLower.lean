import AutarkyMemoSearch
import SharedResidualTrace

/-! Complete closed-set keys can remain exponential even on connected inputs. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib.Logic.PL Finset

private def prefixRows (n : Nat) : CNF Nat := (List.range n).map fun i => [(2 * i, true), (2 * i + 1, true)]

private def hubRows (n : Nat) : CNF Nat :=
  [[(2 * n, true)], [(2 * n, false)], [(2 * n + 1, true)], [(2 * n + 1, false)]]

private def bridgeRows (n v : Nat) : CNF Nat :=
  [[(v, true), (2 * n, true), (2 * n + 1, true)], [(v, false), (2 * n, true), (2 * n + 1, true)]]

def connectedFamily (n : Nat) : CNF Nat :=
  (prefixRows n ++ hubRows n) ++ (List.range (2 * n)).flatMap (bridgeRows n)

private theorem vars_append (a b : CNF Nat) : CNF.vars (a ++ b) = a.vars ++ b.vars := by
  simp [CNF.vars]

private theorem prefix_vars (n : Nat) : (prefixRows n).vars = List.range (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have split : prefixRows (n + 1) = prefixRows n ++ [[(2 * n, true), (2 * n + 1, true)]] := by
      simp [prefixRows, List.range_succ]
    rw [split, vars_append, ih]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ]
    simp [CNF.vars, List.append_assoc]

private theorem hub_row (n : Nat) {v : Nat} (hub : v = 2 * n ∨ v = 2 * n + 1) (s : Bool) :
    [(v, s)] ∈ connectedFamily n := by
  apply List.mem_append_left
  apply List.mem_append_right
  rcases hub with rfl | rfl <;> cases s <;> simp [hubRows]

private theorem bridge_row (n : Nat) {v : Nat} (source : v < 2 * n) (s : Bool) :
    [(v, s), (2 * n, true), (2 * n + 1, true)] ∈ connectedFamily n := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr source, by cases s <;> simp [bridgeRows]⟩

theorem connectedFamily_var_iff (n v : Nat) : v ∈ (connectedFamily n).vars ↔ v < 2 * n + 2 := by
  constructor
  · rw [connectedFamily, vars_append, vars_append, prefix_vars]
    intro member
    rcases List.mem_append.mp member with old | more
    · rcases List.mem_append.mp old with pref | hub
      · have wide := List.mem_range.mp pref
        omega
      · simp [hubRows, CNF.vars] at hub
        omega
    · obtain ⟨c, hc, sign, literal⟩ := CNF.mem_vars.mp more
      obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hc
      have source := List.mem_range.mp hw
      simp only [bridgeRows, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp at literal <;> omega
  · intro bound
    by_cases source : v < 2 * n
    · rw [connectedFamily, vars_append, vars_append, prefix_vars]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.mpr source))
    · exact CNF.mem_vars.mpr ⟨[(v, true)], hub_row n (by omega) true, true, by simp⟩

private def polarity (bits : Nat → Bool) (v : Nat) : Bool := if v % 2 = 0 then bits (v / 2) else true

@[simp] private theorem polarity_even (bits : Nat → Bool) (i : Nat) : polarity bits (2 * i) = bits i := by
  have even : 2 * i % 2 = 0 := by omega
  have half : 2 * i / 2 = i := by omega
  simp [polarity, even, half]

@[simp] private theorem polarity_odd (bits : Nat → Bool) (i : Nat) : polarity bits (2 * i + 1) = true := by
  simp [polarity]

private def configured (n k : Nat) (bits : Nat → Bool) : Finset Nat :=
  (allMarks (connectedFamily n)).filter fun p => ∀ v ∈ List.range k, p ≠ rail (v, !(polarity bits v))

private theorem rail_eq {v w : Nat} {s t : Bool} : rail (v, s) = rail (w, t) ↔ v = w ∧ s = t := by
  cases s <;> cases t <;> simp [rail, original, complement] <;> omega

private theorem configured_mem (n k : Nat) (bits : Nat → Bool) (v : Nat) (s : Bool) :
    rail (v, s) ∈ configured n k bits ↔ v < 2 * n + 2 ∧ (v < k → s = polarity bits v) := by
  have existsMark : rail (v, s) ∈ allMarks (connectedFamily n) ↔ v < 2 * n + 2 := by
    rw [mem_allMarks]
    constructor
    · rintro ⟨w, hw, t, same⟩
      have h := (rail_eq.mp same).1
      simpa only [h] using (connectedFamily_var_iff n w).mp hw
    · intro bound
      exact ⟨v, (connectedFamily_var_iff n v).mpr bound, s, rfl⟩
  simp only [configured, Finset.mem_filter, existsMark, List.mem_range]
  apply and_congr Iff.rfl
  constructor
  · intro avoid hp
    have h := avoid v hp
    cases h₁ : polarity bits v <;> cases s <;> simp_all
  · intro release w hw eq
    rcases rail_eq.mp eq with ⟨rfl, sign⟩
    have same := release hw
    cases h : polarity bits v <;> simp_all

private theorem configured_step (n k : Nat) (bits : Nat → Bool) :
    (configured n k bits).erase (rail (k, !(polarity bits k))) = configured n (k + 1) bits := by
  ext p
  simp only [configured, Finset.mem_erase, Finset.mem_filter, List.mem_range]
  constructor
  · rintro ⟨now, allowed, earlier⟩
    refine ⟨allowed, fun v hv => ?_⟩
    by_cases h : v < k
    · exact earlier v h
    · have same : v = k := by omega
      exact same.symm ▸ now
  · rintro ⟨allowed, every⟩
    exact ⟨every k (by omega), allowed, fun v hv => every v (by omega)⟩

private theorem configured_safe (n k : Nat) (bits : Nat → Bool) (cap : k ≤ 2 * n) :
    Autarky (relaxedAutarky (connectedFamily n)) (configured n k bits) (fun _ => true) := by
  apply (relaxed_safe_iff _ _).mpr
  intro c hc _ _ _ _
  rcases List.mem_append.mp hc with early | linked
  · rcases List.mem_append.mp early with beginning | hub
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp beginning
      have bound := List.mem_range.mp hi
      exact ⟨(2 * i + 1, true), by simp, (configured_mem n k bits _ _).mpr ⟨by omega, by simp⟩⟩
    · simp only [hubRows, List.mem_cons, List.not_mem_nil, or_false] at hub
      rcases hub with rfl | rfl | rfl | rfl <;> refine ⟨_, List.mem_singleton_self _, (configured_mem n k bits _ _).mpr ?_⟩ <;>
        exact ⟨by omega, fun h => (show False by omega).elim⟩
  · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp linked
    simp only [bridgeRows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      exact ⟨(2 * n, true), by simp, (configured_mem n k bits _ _).mpr ⟨by omega, fun h => (show False by omega).elim⟩⟩

private theorem configured_closed (n k : Nat) (bits : Nat → Bool) (cap : k ≤ 2 * n) :
    close (connectedFamily n) (configured n k bits) = configured n k bits :=
  Finset.Subset.antisymm (close_subset _ _) (close_greatest (configured_safe n k bits cap) (fun _ h => h))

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

private theorem configured_pick (n k : Nat) (bits : Nat → Bool) (bound : k < 2 * n) :
    pickConflict (connectedFamily n) (configured n k bits) = some k := by
  let test := fun w => decide (original w ∈ configured n k bits ∧ complement w ∈ configured n k bits)
  have yes : test k = true := by
    have a := (configured_mem n k bits k true).mpr ⟨by omega, fun h => (Nat.lt_irrefl k h).elim⟩
    have b := (configured_mem n k bits k false).mpr ⟨by omega, fun h => (Nat.lt_irrefl k h).elim⟩
    exact decide_eq_true ⟨a, b⟩
  have prior (w : Nat) (early : w < k) : test w = false := by
    apply decide_eq_false_iff_not.mpr
    rintro ⟨pos, neg⟩
    have a := ((configured_mem n k bits w true).mp pos).2 early
    have b := ((configured_mem n k bits w false).mp neg).2 early
    exact (by decide : true ≠ false) (a.trans b.symm)
  change (connectedFamily n).vars.find? test = _
  rw [connectedFamily, vars_append, vars_append, prefix_vars, List.find?_append, List.find?_append,
    range_find bound yes prior]
  rfl

private theorem no_autarky (n : Nat) : ¬ NonemptyAutarky (connectedFamily n) := by
  rintro ⟨selected, values, sub, ⟨v, used⟩, safe⟩
  have hubs (w : Nat) (hub : w = 2 * n ∨ w = 2 * n + 1) : w ∉ selected := by
    intro assigned
    obtain ⟨l, hl, _, sign⟩ := safe _ (hub_row n hub (!(values w)))
      ⟨(w, !(values w)), by simp, assigned⟩
    have same : l = (w, !(values w)) := List.mem_singleton.mp hl
    subst l
    cases h : values w <;> simp [h] at sign
  have bound := (connectedFamily_var_iff n v).mp (List.mem_toFinset.mp (sub used))
  by_cases early : v < 2 * n
  · obtain ⟨l, hl, picked, good⟩ := safe _ (bridge_row n early (!(values v)))
      ⟨(v, !(values v)), by simp, used⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · cases h : values v <;> simp [h] at good
    · exact hubs (2 * n) (Or.inl rfl) picked
    · exact hubs (2 * n + 1) (Or.inr rfl) picked
  · exact hubs v (by omega) used

private theorem configured_path (n k : Nat) (bits : Nat → Bool) (bound : k ≤ 2 * n) :
    Reached (memoStep (connectedFamily n)) (close (connectedFamily n) (allMarks (connectedFamily n)))
      (configured n k bits) := by
  induction k with
  | zero =>
    have start : configured n 0 bits = allMarks (connectedFamily n) := by ext p; simp [configured]
    have closed := configured_closed n 0 bits (by omega)
    rw [start] at closed ⊢
    rw [closed]
    exact .initial
  | succ k ih =>
    have early : k < 2 * n := by omega
    have used : (configured n k bits).Nonempty :=
      ⟨rail (k, true), (configured_mem n k bits _ _).mpr ⟨by omega, fun h => (Nat.lt_irrefl _ h).elim⟩⟩
    have step : memoStep (connectedFamily n) (configured n k bits) =
        .branch [close (connectedFamily n) ((configured n k bits).erase (original k)),
          close (connectedFamily n) ((configured n k bits).erase (complement k))] := by
      simp only [memoStep, configured_closed n k bits early.le, used, ite_true, configured_pick n k bits early]
    apply Reached.child (ih early.le) step
    have next := congrArg (close (connectedFamily n)) (configured_step n k bits)
    rw [configured_closed n (k + 1) bits bound] at next
    cases h : polarity bits k <;> simp [h, rail] at next <;> simp [next]

theorem connectedFamily_size (n : Nat) : (connectedFamily n).length = 5 * n + 4 := by
  have links (names : List Nat) : (names.flatMap (bridgeRows n)).length = 2 * names.length := by
    induction names with
    | nil => simp
    | cons v rest ih => simp [bridgeRows, ih, Nat.mul_succ]
  simp [connectedFamily, prefixRows, hubRows, links]
  omega

theorem connectedFamily_width (n : Nat) : ∀ c ∈ connectedFamily n, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with early | late
  · rcases List.mem_append.mp early with first | units
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
      simp
    · simp only [hubRows, List.mem_cons, List.not_mem_nil, or_false] at units
      rcases units with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨w, _, row⟩ := List.mem_flatMap.mp late
    simp only [bridgeRows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl <;> simp

/-- The two central variables can be removed by the earlier unsupported-sign
    test. The exponential bound concerns the specified first-conflict rule. -/
theorem hub_probe (n : Nat) (eligible : Finset Nat) {v : Nat} (hub : v = 2 * n ∨ v = 2 * n + 1) (s : Bool) :
    rail (v, s) ∉ close (connectedFamily n) (eligible.erase (rail (v, !s))) := by
  intro present
  have demand := (relaxed_safe_iff _ _).mp (close_safe (connectedFamily n) (eligible.erase (rail (v, !s))))
    _ (hub_row n hub (!s))
  obtain ⟨l, hl, hit⟩ := demand (v, !s) (by simp) s present
  have same : l = (v, !s) := List.mem_singleton.mp hl
  subst l
  exact (Finset.mem_erase.mp (close_subset _ _ hit)).1 rfl

theorem source_probe_after_hubs (n : Nat) (eligible : Finset Nat)
    (left : rail (2 * n, true) ∉ eligible) (right : rail (2 * n + 1, true) ∉ eligible)
    {v : Nat} (source : v < 2 * n) (s : Bool) :
    rail (v, s) ∉ close (connectedFamily n) (eligible.erase (rail (v, !s))) := by
  intro present
  have demand := (relaxed_safe_iff _ _).mp (close_safe (connectedFamily n) (eligible.erase (rail (v, !s))))
    _ (bridge_row n source (!s))
  obtain ⟨l, hl, hit⟩ := demand (v, !s) (by simp) s present
  have retained := Finset.mem_erase.mp (close_subset _ _ hit)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact retained.1 rfl
  · exact left retained.2
  · exact right retained.2

private def chosenBits {n : Nat} (choice : Fin n → Bool) (i : Nat) : Bool :=
  if inRange : i < n then choice ⟨i, inRange⟩ else false

private theorem final_marks_injective (n : Nat) :
    Function.Injective (fun choice : Fin n → Bool => configured n (2 * n) (chosenBits choice)) := by
  intro x y same
  change configured n (2 * n) (chosenBits x) = configured n (2 * n) (chosenBits y) at same
  funext i
  have early : 2 * i.val < 2 * n := by have hi := i.isLt; omega
  have marked : rail (2 * i.val, x i) ∈ configured n (2 * n) (chosenBits x) :=
    (configured_mem n (2 * n) (chosenBits x) _ _).mpr ⟨by omega, fun _ => by simp [chosenBits, i.isLt]⟩
  rw [same] at marked
  have equal := ((configured_mem n (2 * n) (chosenBits y) _ _).mp marked).2 early
  simpa [chosenBits, i.isLt] using equal

/-- Any completed rejection of this input order visits an exponential number of
    distinct complete closed sign sets, even with global exact memoization. -/
theorem connectedFamily_keys_lower (n : Nat) (budget : Nat)
    (rejected : explore (memoStep (connectedFamily n)) budget []
      [close (connectedFamily n) (allMarks (connectedFamily n))] = some false) :
    2 ^ n ≤ (callTrace (memoStep (connectedFamily n)) budget []
      [close (connectedFamily n) (allMarks (connectedFamily n))]).length := by
  let trace := callTrace (memoStep (connectedFamily n)) budget [] [close (connectedFamily n) (allMarks (connectedFamily n))]
  let encode (choice : Fin n → Bool) : ↑trace.toFinset :=
    ⟨configured n (2 * n) (chosenBits choice), List.mem_toFinset.mpr
      (reached_mem_rejected rejected (configured_path n (2 * n) (chosenBits choice) le_rfl))⟩
  have injective : Function.Injective encode := fun _ _ equal => final_marks_injective n (congrArg Subtype.val equal)
  have bound : Fintype.card (↑trace.toFinset) ≤ trace.length := by
    rw [Fintype.card_coe]
    exact List.toFinset_card_le trace
  simpa [Fintype.card_fun] using (Fintype.card_le_of_injective encode injective).trans bound

theorem connectedFamily_rejects (n : Nat) : memoAutarky (connectedFamily n) = some false := by
  obtain ⟨answer, ran, correct⟩ := memoAutarky_correct (connectedFamily n)
  cases answer
  · exact ran
  · exact (no_autarky n (correct.mp rfl)).elim

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.connectedFamily_keys_lower
#print axioms AutarkyConflictSearch.connectedFamily_rejects
#print axioms AutarkyConflictSearch.hub_probe
#print axioms AutarkyConflictSearch.source_probe_after_hubs
