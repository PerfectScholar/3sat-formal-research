import ResidualGuardSupportPacking

namespace CanonicalResidual.GuardSupport.Packing

abbrev State (α : Type) := List (List α) × List α

def advance {α : Type} [DecidableEq α] (s : State α) : State α :=
  match choose s.1 with
  | none => s
  | some ps => (remaining s.1 ps, ps.map Prod.snd ++ s.2)

def PeelingWithin (s : State α) (budget : Nat) : Prop :=
  ∃ t : Finset α, Covers s.1 t ∧ t.card + s.2.length ≤ budget

theorem advance_exact {α : Type} [DecidableEq α] (s : State α) (budget : Nat) :
    PeelingWithin (advance s) budget ↔ PeelingWithin s budget := by
  cases take : choose s.1 with
  | none => rw [advance, take]
  | some ps =>
    have exactStep := remove_exact (choose_valid take) (budget - s.2.length)
    rw [advance, take]
    constructor
    · rintro ⟨t, hit, cap⟩
      have sum : t.card + (ps.length + s.2.length) ≤ budget := by
        simpa [List.length_append, List.length_map] using cap
      obtain ⟨u, yes, cost⟩ := exactStep.mpr ⟨by omega, t, hit, by omega⟩
      exact ⟨u, yes, by omega⟩
    · rintro ⟨t, hit, cap⟩
      obtain ⟨h, u, yes, cost⟩ := exactStep.mp ⟨t, hit, by omega⟩
      refine ⟨u, yes, ?_⟩
      simp only [List.length_append, List.length_map]
      omega

def Accounted (original : List (List α)) (s : State α) : Prop :=
  ∀ r ∈ original, r ∈ s.1 ∨ ∃ p ∈ r, p ∈ s.2

theorem advance_accounted {α : Type} [DecidableEq α] {original : List (List α)} {s : State α}
    (before : Accounted original s) : Accounted original (advance s) := by
  cases take : choose s.1 with
  | none => simpa [advance, take] using before
  | some ps =>
    have valid := choose_valid take
    intro r used
    rw [advance, take]
    rcases before r used with pending | paid
    · cases status : touches ps r with
      | false => exact .inl (mem_remaining.mpr ⟨pending, status⟩)
      | true =>
        have pass := List.all_eq_true.mp valid.clearsAll r pending
        have yes : hits ps r = true := by simpa [status] using pass
        obtain ⟨p, h, seen⟩ := List.any_eq_true.mp yes
        exact .inr ⟨p.2, of_decide_eq_true seen, List.mem_append_left _ (List.mem_map_of_mem h)⟩
    · obtain ⟨p, h, earlier⟩ := paid
      exact .inr ⟨p, h, List.mem_append_right _ earlier⟩

theorem advance_sublist {α : Type} [DecidableEq α] (s : State α) : (advance s).1.Sublist s.1 := by
  unfold advance
  cases choose s.1
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem advance_decreases {α : Type} [DecidableEq α] (s : State α) (changed : advance s ≠ s) :
    (advance s).1.length < s.1.length := by
  cases take : choose s.1 with
  | none => exact (changed (by simp [advance,take])).elim
  | some ps => simpa [advance, take] using remaining_decreases (choose_valid take)

theorem choose_length_le_two {α : Type} [DecidableEq α] {f : List (List α)} {ps : List (Pick α)}
    (ok : choose f = some ps) : ps.length ≤ 2 := by
  unfold choose at ok
  cases first : chooseOne f with
  | some p =>
    simp only [first, Option.some.injEq] at ok
    subst ps
    simp
  | none =>
    cases second : chooseTwo f with
    | none => simp [first,second] at ok
    | some pq =>
      obtain ⟨p,q⟩ := pq
      simp only [first, second, Option.map_some, Option.some.injEq] at ok
      subst ps
      simp

theorem advance_picks {α : Type} [DecidableEq α] {s : State α} :
    (advance s).2.length ≤ s.2.length + 2 ∧ (advance s).2 ⊆ s.1.flatten ++ s.2 := by
  cases take : choose s.1 with
  | none =>
    simp only [advance, take]
    exact ⟨by omega, fun _ h => List.mem_append_right _ h⟩
  | some ps =>
    have ok := choose_valid take
    rw [advance, take]
    constructor
    · have bound := choose_length_le_two take
      simp only [List.length_append, List.length_map]
      omega
    · intro p present
      rcases List.mem_append.mp present with fresh | past
      · obtain ⟨q, included, rfl⟩ := List.mem_map.mp fresh
        have inside := ok.inFormula q included
        exact List.mem_append_left _ (List.mem_flatten.mpr ⟨q.1, inside.1, inside.2⟩)
      · exact List.mem_append_right _ past

def start (f : List (List α)) : State α := (f, [])

def rounds {α : Type} [DecidableEq α] (f : List (List α)) (k : Nat) : State α := (advance^[k]) (start f)

theorem rounds_succ {α : Type} [DecidableEq α] (f : List (List α)) (k : Nat) :
    rounds f (k+1) = advance (rounds f k) := Function.iterate_succ_apply' advance k (start f)

def reduce {α : Type} [DecidableEq α] (f : List (List α)) : State α := rounds f f.length

theorem rounds_invariant {α : Type} [DecidableEq α] (f : List (List α)) (k : Nat) :
    (rounds f k).1.Sublist f ∧ (rounds f k).2 ⊆ f.flatten ∧ (rounds f k).2.length ≤ 2*k := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _, by simp [rounds,start], by simp [rounds,start]⟩
  | succ k ih =>
    rw [rounds_succ]
    have picks := advance_picks (s := rounds f k)
    refine ⟨(advance_sublist _).trans ih.1, ?_, by omega⟩
    intro p used
    rcases List.mem_append.mp (picks.2 used) with front | past
    · obtain ⟨r, included, on⟩ := List.mem_flatten.mp front
      exact List.mem_flatten.mpr ⟨r, ih.1.subset included, on⟩
    · exact ih.2.1 past

theorem rounds_exact {α : Type} [DecidableEq α] (f : List (List α)) (k budget : Nat) :
    PeelingWithin (rounds f k) budget ↔ Within f budget := by
  induction k with
  | zero => simp [rounds,start,PeelingWithin,Within]
  | succ k ih =>
    rw [rounds_succ]
    exact (advance_exact ..).trans ih

theorem rounds_accounted {α : Type} [DecidableEq α] (f : List (List α)) (k : Nat) : Accounted f (rounds f k) := by
  induction k with
  | zero => exact fun r h => .inl h
  | succ k ih => rw [rounds_succ]; exact advance_accounted ih

private theorem fixed_after {α : Type} [DecidableEq α] (s : State α) (n : Nat) (fuel : s.1.length ≤ n) :
    advance ((advance^[n]) s) = (advance^[n]) s := by
  induction n generalizing s with
  | zero =>
    have empty : s.1 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fuel)
    change advance s = s
    have no : choose s.1 = none := by rw [empty]; rfl
    simp [advance,no]
  | succ n ih =>
    by_cases fixed : advance s = s
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.lt_succ_iff.mp ((advance_decreases s fixed).trans_le fuel))

theorem reduce_fixed {α : Type} [DecidableEq α] (f : List (List α)) : advance (reduce f) = reduce f :=
  fixed_after (start f) f.length (by rfl)

theorem reduce_no_batch {α : Type} [DecidableEq α] (f : List (List α)) : choose (reduce f).1 = none := by
  cases take : choose (reduce f).1 with
  | none => rfl
  | some ps =>
    have decrease := remaining_decreases (choose_valid take)
    have eq : remaining (reduce f).1 ps = (reduce f).1 := by
      simpa only [advance, take] using congrArg Prod.fst (reduce_fixed f)
    rw [eq] at decrease
    exact (Nat.lt_irrefl _ decrease).elim

theorem closed_minimum {α : Type} [DecidableEq α] {f : List (List α)} (done : (reduce f).1 = []) :
    Covers f (reduce f).2.toFinset ∧ (reduce f).2.toFinset.card = (reduce f).2.length ∧
      ∀ s : Finset α, Covers f s → (reduce f).2.toFinset.card ≤ s.card := by
  have covered : Covers f (reduce f).2.toFinset := by
    intro r inF
    rcases rounds_accounted f f.length r inF with pending | picked
    · change r ∈ (reduce f).1 at pending
      rw [done] at pending
      simp at pending
    · obtain ⟨p, chosen, present⟩ := picked
      exact ⟨p, chosen, List.mem_toFinset.mpr present⟩
  have floor (s : Finset α) (ok : Covers f s) : (reduce f).2.length ≤ s.card := by
    obtain ⟨r, _, bound⟩ := (rounds_exact f f.length s.card).mpr ⟨s, ok, le_rfl⟩
    change r.card + (reduce f).2.length ≤ s.card at bound
    omega
  have size := Nat.le_antisymm (List.toFinset_card_le (reduce f).2) (floor _ covered)
  exact ⟨covered, size, fun s h => size.le.trans (floor s h)⟩

def answer {α : Type} [DecidableEq α] (s : State α) (budget : Nat) : Option Bool :=
  if decide (budget < s.2.length) || s.1.contains [] then some false
  else if s.1.isEmpty then some true else none

theorem answer_exact {α : Type} [DecidableEq α] {s : State α} {budget : Nat} {bit : Bool}
    (found : answer s budget = some bit) : bit = true ↔ PeelingWithin s budget := by
  cases refuted : (decide (budget < s.2.length) || s.1.contains []) with
  | true =>
    rw [answer, ite_eq_left refuted] at found
    cases Option.some.inj found
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨t, covered, bound⟩
    rcases Bool.or_eq_true_iff.mp refuted with tooSmall | emptyRow
    · have excess := of_decide_eq_true tooSmall
      omega
    · simpa using covered [] (List.contains_iff_mem.mp emptyRow)
  | false =>
    have allowed := Bool.eq_false_iff.mp refuted
    rw [answer, ite_eq_right allowed] at found
    have within : s.2.length ≤ budget := by
      by_contra! h
      exact allowed (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true h)))
    cases empty : s.1.isEmpty with
    | false => simp [empty] at found
    | true =>
      rw [ite_eq_left empty] at found
      cases Option.some.inj found
      have nilRows := List.isEmpty_iff.mp empty
      simp only [true_iff]
      exact ⟨∅, by simp [nilRows,Covers], by simpa using within⟩

end CanonicalResidual.GuardSupport.Packing

#print axioms CanonicalResidual.GuardSupport.Packing.closed_minimum
