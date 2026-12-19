import AffineConditionalSyndromeSharedCut

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

open Cslib Cslib.BitString

set_option maxHeartbeats 1900000

def both (x y : Option Bool) : Option Bool :=
  if x == some false || y == some false then some false
  else if x == some true && y == some true then some true else none

def anyReply (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some true) then some true
  else if answers.contains none then none else some false

private theorem both_true (x y : Option Bool) :
    both x y = some true ↔ x = some true ∧ y = some true := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide

private theorem both_false (x y : Option Bool) :
    both x y = some false ↔ x = some false ∨ y = some false := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide

private theorem both_exact {x y : Option Bool} {P Q : Prop}
    (cx : ∀ a, x = some a → (a = true ↔ P))
    (cy : ∀ b, y = some b → (b = true ↔ Q))
    {v : Bool} (out : both x y = some v) : v = true ↔ P ∧ Q := by
  cases v with
  | false =>
    rcases (both_false x y).mp out with hx | hy
    · simp [← cx false hx]
    · simp [← cy false hy]
  | true =>
    obtain ⟨a,b⟩ := (both_true x y).mp out
    simp [← cx true a,← cy true b]

private theorem anyReply_exact {α : Type} {xs : List α} {check : α → Option Bool} {target : α → Prop}
    (correct : ∀ a ∈ xs,∀ b,check a = some b → (b = true ↔ target a))
    {v : Bool} (out : anyReply (xs.map check) = some v) :
    v = true ↔ ∃ a ∈ xs,target a := by
  by_cases good : some true ∈ xs.map check
  · obtain ⟨a,used,found⟩ := List.mem_map.mp good
    have eq : true = v := Option.some.inj (by simpa [anyReply,good] using out)
    exact ⟨fun _ => ⟨a,used,(correct a used true found).mp rfl⟩,fun _ => eq.symm⟩
  · by_cases unknown : none ∈ xs.map check
    · simp [anyReply,good,unknown] at out
    · have eq : false = v := Option.some.inj (by simpa [anyReply,good,unknown] using out)
      have no : ¬ ∃ a ∈ xs,target a := by
        rintro ⟨a,used,hit⟩
        have membership : check a ∈ xs.map check := List.mem_map_of_mem used
        cases returned : check a with
        | none => exact unknown (returned ▸ membership)
        | some b =>
          have yes : b = true := (correct a used b returned).mpr hit
          exact good (yes ▸ returned ▸ membership)
      simp [← eq,no]

def answer (q : Cut) (hint : Interface) (h : Bits) : Option Bool :=
  let ends := endpoints q hint h
  both (BasisComponents.solve (ends.1,q.2.1)) (BasisComponents.solve (ends.2,q.2.2))

theorem answer_sound {q : Cut} {hint : Interface} {h : Bits} {v : Bool}
    (found : answer q hint h = some v) :
    v = true ↔
      RePair.HasSum ((endpoints q hint h).1,q.2.1) ∧ RePair.HasSum ((endpoints q hint h).2,q.2.2) :=
  both_exact (fun _ s => BasisComponents.solve_sound s) (fun _ s => BasisComponents.solve_sound s) found

def withInterface (k : Nat) (q : Cut) (hint : Interface) : Option Bool :=
  if hint.2.length ≤ k && validate q hint then
    anyReply ((enumerate q.1.length k hint.2).map (answer q hint))
  else none

theorem withInterface_sound {k : Nat} {q : Cut} (wide : Width q) {hint : Interface}
    {v : Bool} (found : withInterface k q hint = some v) : v = true ↔ HasSum q := by
  unfold withInterface at found
  split at found
  · rename_i admitted
    have pass := Bool.and_eq_true_iff.mp admitted
    exact (anyReply_exact (fun _ _ _ h => answer_sound h) found).trans
      (factor_exact wide pass.2 (of_decide_eq_true pass.1)).symm
  · contradiction

def attempt (k : Nat) (q : Cut) : Option Bool :=
  let norm := normalize q
  if inSpan (norm.2.1 ++ norm.2.2).flatten norm.1 then
    withInterface k norm (propose norm)
  else some false

theorem attempt_sound {k : Nat} {q : Cut} {v : Bool} (found : attempt k q = some v) :
    v = true ↔ HasSum q := by
  let norm := normalize q
  change (if inSpan (norm.2.1 ++ norm.2.2).flatten norm.1 then
    withInterface k norm (propose norm) else some false) = some v at found
  cases ready : inSpan (norm.2.1 ++ norm.2.2).flatten norm.1 with
  | true =>
    rw [ite_eq_left ready] at found
    exact (withInterface_sound (normalize_width q) found).trans
      (normalize_exact q).symm
  | false =>
    rw [ite_eq_right (fun h => Bool.false_ne_true (ready.symm.trans h))] at found
    have eq : false = v := Option.some.inj found
    have impossible : ¬ HasSum norm := fun yes =>
      Bool.false_ne_true (ready.symm.trans ((inSpan_exact _ _).mpr (choices_span yes)))
    have no : ¬ HasSum q := fun h => impossible ((normalize_exact q).mp h)
    simp [← eq,no]

def cutAt (q : Instance) (i : Nat) : Cut := (q.1,q.2.take i,q.2.drop i)

theorem cutAt_exact (q : Instance) (i : Nat) : HasSum (cutAt q i) ↔ RePair.HasSum q := by
  simp only [HasSum,cutAt,List.take_append_drop]

def positions (q : Instance) : List Nat := (List.range (q.2.length-1)).map Nat.succ

def firstCut (k : Nat) (q : Instance) : Option Nat :=
  (positions q).find? (fun i => (attempt k (cutAt q i)).isSome)

def scan (k : Nat) (q : Instance) : Option Bool :=
  (firstCut k q).bind (fun i => attempt k (cutAt q i))

theorem scan_sound {k : Nat} {q : Instance} {v : Bool} (found : scan k q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases h : firstCut k q with
  | none => simp [scan,h] at found
  | some i =>
    exact (attempt_sound (by simpa [scan,h] using found : attempt k (cutAt q i) = some v)).trans
      (cutAt_exact q i)

def solve (q : Instance) : Option Bool := (scan 1 q).orElse (fun _ => BasisComponents.solve q)

theorem solve_sound {q : Instance} {v : Bool} (found : solve q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases h : scan 1 q with
  | none => exact BasisComponents.solve_sound (by simpa [solve,h] using found)
  | some _ =>
    have known : scan 1 q = some v := by
      rw [h]
      simpa [solve,h] using found
    exact scan_sound known

theorem solve_retains {q : Instance} {v : Bool} (prior : BasisComponents.solve q = some v) :
    solve q = some v := by
  cases got : scan 1 q with
  | none => simp [solve,got,prior]
  | some b =>
    have same : b = v := Bool.eq_iff_iff.mpr ((scan_sound got).trans (BasisComponents.solve_sound prior).symm)
    simp [solve,got,same]

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

