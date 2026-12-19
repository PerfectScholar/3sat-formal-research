import ResidualGuardSupportFoldingDiscovery
import ResidualGuardSupportPackingRun

namespace CanonicalResidual.GuardSupport.Folding

open Packing (Within)

abbrev State (α : Type) := List (List α) × Nat

def pickStep {α : Type} [DecidableEq α] (f : List (List α)) : Option (State α) :=
  match chooseDirect f with
  | some t => some (fold f t, 1)
  | none => (Packing.choose f).map (fun ps => (Packing.remaining f ps, ps.length))

theorem pickStep_as_choose {α : Type} [DecidableEq α] (f : List (List α)) :
    pickStep f = (match choose f with
      | some t => some (fold f t, 1)
      | none => (Packing.choose f).map (fun ps => (Packing.remaining f ps, ps.length))) := by
  rw [pickStep,chooseDirect_eq_choose]

structure StepValid (f : List (List α)) (out : State α) : Prop where
  decreases : out.1.length < f.length
  cost : out.2 ≤ 2
  widths : (out.1.map List.length).Sublist (f.map List.length)
  scope : out.1.flatten ⊆ f.flatten
  exactOn : ∀ k : Nat, Within f k ↔ out.2 ≤ k ∧ Within out.1 (k - out.2)

private theorem fold_scope {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α}
    (ok : Valid f t) : (fold f t).flatten ⊆ f.flatten := by
  intro p used
  obtain ⟨row, included, picked⟩ := List.mem_flatten.mp used
  obtain ⟨before, inside, rfl⟩ := List.mem_map.mp included
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp picked
  by_cases merged : v = t.2.2
  · obtain ⟨left, listed, witness⟩ := ok.left
    have keep : t.2.1 ∈ f.flatten := List.mem_flatten.mpr ⟨left,listed,(pairRow_exact.mp witness).2.1⟩
    simpa [identify, merged] using keep
  · have old := List.mem_flatten.mpr ⟨before,(mem_outside.mp inside).1,hv⟩
    simpa [identify, merged] using old

theorem pickStep_valid {α : Type} [DecidableEq α] {f : List (List α)} {out : State α}
    (found : pickStep f = some out) : StepValid f out := by
  rw [pickStep_as_choose] at found
  cases picked : choose f with
  | some t =>
    simp only [picked, Option.some.injEq] at found
    subst out
    have ok := choose_valid picked
    refine ⟨fold_decreases ok, by simp, ?_, fold_scope ok, fold_exact ok⟩
    have shape : ((fold f t).map List.length) = (outside f t.1).map List.length := by
      simp [fold, List.map_map, Function.comp_def]
    rw [shape]
    exact (List.filter_sublist : (outside f t.1).Sublist f).map _
  | none =>
    cases batch : Packing.choose f with
    | none => simp [picked,batch] at found
    | some ps =>
      simp only [picked, batch, Option.map_some, Option.some.injEq] at found
      subst out
      have ok := Packing.choose_valid batch
      refine ⟨Packing.remaining_decreases ok, Packing.choose_length_le_two batch,
        (List.filter_sublist : (Packing.remaining f ps).Sublist f).map _, ?_, Packing.remove_exact ok⟩
      intro p used
      obtain ⟨r, inTail, inside⟩ := List.mem_flatten.mp used
      exact List.mem_flatten.mpr ⟨r,(Packing.mem_remaining.mp inTail).1,inside⟩

def advance {α : Type} [DecidableEq α] (s : State α) : State α :=
  match pickStep s.1 with
  | none => s
  | some (g,k) => (g, k + s.2)

def WithinState (s : State α) (budget : Nat) : Prop :=
  ∃ t : Finset α, Covers s.1 t ∧ t.card + s.2 ≤ budget

theorem advance_exact {α : Type} [DecidableEq α] (s : State α) (budget : Nat) :
    WithinState (advance s) budget ↔ WithinState s budget := by
  cases taken : pickStep s.1 with
  | none => simp only [advance,taken]
  | some out =>
    obtain ⟨g, k⟩ := out
    have eq := (pickStep_valid taken).exactOn (budget - s.2)
    simp only [advance, taken]
    constructor
    · rintro ⟨t, hit, cap⟩
      change t.card + (k+s.2) ≤ budget at cap
      obtain ⟨u, yes, size⟩ := eq.mpr ⟨by omega,t,hit,by omega⟩
      exact ⟨u,yes,by omega⟩
    · rintro ⟨t, hit, cap⟩
      obtain ⟨_,u,yes,size⟩ := eq.mp ⟨t,hit,by omega⟩
      refine ⟨u,yes,?_⟩
      change u.card + (k+s.2) ≤ budget
      omega

theorem advance_decreases {α : Type} [DecidableEq α] (s : State α) (h : advance s ≠ s) :
    (advance s).1.length < s.1.length := by
  cases taken : pickStep s.1 with
  | none => exact (h (by simp [advance,taken])).elim
  | some out =>
    obtain ⟨g,k⟩ := out
    simpa [advance,taken] using (pickStep_valid taken).decreases

def start (f : List (List α)) : State α := (f,0)

def rounds {α : Type} [DecidableEq α] (f : List (List α)) (k : Nat) : State α := (advance^[k]) (start f)

def reduce {α : Type} [DecidableEq α] (f : List (List α)) : State α := rounds f f.length

theorem rounds_exact {α : Type} [DecidableEq α] (f : List (List α)) (k budget : Nat) :
    WithinState (rounds f k) budget ↔ Within f budget := by
  induction k with
  | zero => simp [rounds,start,WithinState,Within]
  | succ k ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact (advance_exact ..).trans ih

theorem rounds_shape {α : Type} [DecidableEq α] (f : List (List α)) (k : Nat) :
    ((rounds f k).1.map List.length).Sublist (f.map List.length) ∧ (rounds f k).1.flatten ⊆ f.flatten ∧
      (rounds f k).2 ≤ 2*k := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _, fun _ h => h, by simp [rounds,start]⟩
  | succ k ih =>
    rw [rounds,Function.iterate_succ_apply']
    let s := rounds f k
    change ((advance s).1.map List.length).Sublist (f.map List.length) ∧
      (advance s).1.flatten ⊆ f.flatten ∧ (advance s).2 ≤ 2*(k+1)
    cases taken : pickStep s.1 with
    | none =>
      simp only [advance,taken]
      exact ⟨ih.1,ih.2.1,by have h : s.2 ≤ 2*k := ih.2.2; omega⟩
    | some out =>
      obtain ⟨g,fee⟩ := out
      have ok := pickStep_valid taken
      simp only [advance,taken]
      refine ⟨ok.widths.trans ih.1, fun _ seen => ih.2.1 (ok.scope seen), ?_⟩
      have h₁ : s.2 ≤ 2*k := ih.2.2
      have h₂ : fee ≤ 2 := ok.cost
      omega

private theorem fixed_after {α : Type} [DecidableEq α] (s : State α) (n : Nat) (fuel : s.1.length ≤ n) :
    advance ((advance^[n]) s) = (advance^[n]) s := by
  induction n generalizing s with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fuel)
    have no : pickStep s.1 = none := by rw [empty]; rfl
    simp [advance,no]
  | succ n ih =>
    by_cases fixed : advance s = s
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.lt_succ_iff.mp ((advance_decreases s fixed).trans_le fuel))

theorem reduce_fixed {α : Type} [DecidableEq α] (f : List (List α)) : advance (reduce f) = reduce f :=
  fixed_after (start f) f.length (by rfl)

def answer {α : Type} [DecidableEq α] (s : State α) (budget : Nat) : Option Bool :=
  if decide (budget < s.2) || s.1.contains [] then some false
  else if decide (s.1 = []) then some true else none

theorem answer_exact {α : Type} [DecidableEq α] {s : State α} {budget : Nat} {bit : Bool}
    (found : answer s budget = some bit) : bit = true ↔ WithinState s budget := by
  cases rejected : (decide (budget < s.2) || s.1.contains []) with
  | true =>
    rw [answer, ite_eq_left rejected] at found
    cases Option.some.inj found
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨t,covered,cap⟩
    rcases Bool.or_eq_true_iff.mp rejected with spent | empty
    · have size := of_decide_eq_true spent
      omega
    · simpa using covered [] (List.contains_iff_mem.mp empty)
  | false =>
    have allowed := Bool.eq_false_iff.mp rejected
    rw [answer, ite_eq_right allowed] at found
    have room : s.2 ≤ budget := by
      by_contra! h
      exact allowed (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true h)))
    by_cases empty : s.1 = []
    · simp only [empty, decide_true, ite_true] at found
      cases Option.some.inj found
      exact ⟨fun _ => ⟨∅,by simp [empty,Covers],by simpa using room⟩, fun _ => rfl⟩
    · simp [empty] at found

end CanonicalResidual.GuardSupport.Folding

#print axioms CanonicalResidual.GuardSupport.Folding.rounds_exact
