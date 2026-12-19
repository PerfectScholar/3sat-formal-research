import ResidualScopeGuardKnockoutNative

/-! A chain can hide one additional conflict behind independent opposing pairs. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardHidden

open Cslib.Logic.PL

abbrev Word (n : Nat) := Fin n → Bool
abbrev Mask (n : Nat) := Fin n → Bool → Bool

def pairName (i : Nat) : Nat := 4*i+1

def node (i : Nat) : Nat := 4*i+3

def keyName (i : Nat) (b : Bool) : Nat := 4*i + if b then 2 else 0

def link (forward : Bool) (i : Nat) : Clause Nat := [(node i,!forward),(node (i+1),forward)]

def direction {n : Nat} (mode : Option (Word n)) (i : Fin n) (b : Bool) : Bool :=
  mode.elim false fun w => b == w i

def PairFree {n : Nat} (s : Mask n) : Prop := ∀ i, ¬ (s i false = true ∧ s i true = true)

def FullPick {n : Nat} (w : Word n) (s : Mask n) : Prop := ∀ i, s i (w i) = true

def Feasible {n : Nat} (mode : Option (Word n)) (s : Mask n) : Prop :=
  PairFree s ∧ mode.elim True (fun w => ¬ FullPick w s)

def Included {n : Nat} (t s : Mask n) : Prop := ∀ i b, t i b = true → s i b = true

def Holds {n : Nat} (mode : Option (Word n)) (s : Mask n) (a : Nat → Bool) : Prop :=
  (a (node 0) = true ∧ a (node n) = false) ∧
    ∀ i b, s i b = true → a (pairName i) = b ∧ (link (direction mode i b) i.val).eval a = true

theorem link_eval (a : Nat → Bool) (f : Bool) (i : Nat) :
    (link f i).eval a = ((a (node i) == !f) || (a (node (i+1)) == f)) := by
  simp [link,Clause.eval_cons,Literal.eval]

private theorem pair_ne_node (i j : Nat) : pairName i ≠ node j := by unfold pairName node; omega

private theorem pair_injective : Function.Injective pairName := by
  intro i j eq; unfold pairName at eq; omega

private def model {n : Nat} (s : Mask n) (cut : Nat) (v : Nat) : Bool :=
  if v % 4 = 1 then
    if live : (v-1)/4 < n then s ⟨(v-1)/4,live⟩ true else false
  else decide ((v-3)/4 ≤ cut)

private theorem model_pair {n : Nat} (s : Mask n) (cut : Nat) (i : Fin n) :
    model s cut (pairName i) = s i true := by
  have residue : pairName i % 4 = 1 := by simp [pairName]
  have number : (pairName i-1)/4 = i.val := by simp [pairName]
  simp [model,residue,number,i.isLt]

private theorem model_node {n : Nat} (s : Mask n) (cut i : Nat) :
    model s cut (node i) = decide (i ≤ cut) := by
  have residue : node i % 4 ≠ 1 := by simp [node]
  have number : (node i-3)/4 = i := by simp [node]
  simp [model,residue,number]

private theorem model_link {n : Nat} (s : Mask n) (cut i : Nat) (f : Bool)
    (safe : f = true → i ≠ cut) : (link f i).eval (model s cut) = true := by
  rw [link_eval,model_node,model_node]
  cases f
  · by_cases h : i+1 ≤ cut
    · have first : i ≤ cut := by omega
      simp [h,first]
    · simp [h]
  · by_cases h : i ≤ cut
    · have later : i+1 ≤ cut := by have ne := safe rfl; omega
      simp [later]
    · simp [h]

private theorem build_model {n : Nat} {mode : Option (Word n)} {s : Mask n} (free : PairFree s)
    (cut : Nat) (bound : cut < n)
    (safe : ∀ i b, s i b = true → direction mode i b = true → i.val ≠ cut) :
    Holds mode s (model s cut) := by
  refine ⟨⟨by simp [model_node],by simp [model_node,show ¬ n ≤ cut by omega]⟩,fun i b hit => ?_⟩
  refine ⟨?_,model_link s cut i (direction mode i b) (safe i b hit)⟩
  rw [model_pair]
  cases b
  · exact Bool.eq_false_of_not_eq_true (fun yes => free i ⟨hit,yes⟩)
  · exact hit

private theorem forward_forces {n : Nat} {w : Word n} {s : Mask n} {a : Nat → Bool}
    (yes : Holds (some w) s a) (full : FullPick w s) : False := by
  have along (j : Nat) (last : j ≤ n) : a (node j) = true := by
    induction j with
    | zero => exact yes.1.1
    | succ j ih =>
      let i : Fin n := ⟨j,by omega⟩
      have hit := (yes.2 i (w i) (full i)).2
      have sign : direction (some w) i (w i) = true := by simp [direction]
      change (link (direction (some w) i (w i)) j).eval a = true at hit
      rw [sign,link_eval,ih (by omega)] at hit
      simpa using hit
  exact Bool.false_ne_true (yes.1.2.symm.trans (along n (Nat.le_refl _)))

theorem feasible_exact {n : Nat} (positive : 0 < n) (mode : Option (Word n)) (s : Mask n) :
    Feasible mode s ↔ ∃ a, Holds mode s a := by
  classical
  constructor
  · rintro ⟨free,test⟩
    cases mode with
    | none =>
      exact ⟨model s 0,build_model free 0 positive (fun _ _ _ impossible => by simp [direction] at impossible)⟩
    | some w =>
      change ¬ FullPick w s at test
      have missing : ∃ cut : Fin n, s cut (w cut) ≠ true := by simpa only [FullPick,not_forall] using test
      obtain ⟨cut,bad⟩ := missing
      refine ⟨model s cut,build_model free cut cut.isLt ?_⟩
      intro i b hit forward equal
      have same : i = cut := Fin.ext equal
      subst i
      have bit : b = w cut := by simpa [direction] using forward
      exact bad (bit ▸ hit)
  · rintro ⟨a,yes⟩
    refine ⟨fun i both => ?_,?_⟩
    · exact Bool.false_ne_true ((yes.2 i false both.1).1.symm.trans (yes.2 i true both.2).1)
    · cases mode with
      | none => trivial
      | some w => exact forward_forces yes

theorem entailment_exact {n : Nat} (positive : 0 < n) (mode : Option (Word n)) (s t : Mask n) :
    (∀ a, Holds mode s a → Holds mode t a) ↔ ¬ Feasible mode s ∨ Included t s := by
  classical
  constructor
  · intro implication
    by_cases yes : Feasible mode s
    · apply Or.inr
      intro i b used
      by_contra absent
      obtain ⟨a,model⟩ := (feasible_exact positive mode s).mp yes
      let changed := Function.update a (pairName i) (!b)
      have stays (j : Nat) : changed (node j) = a (node j) := by
        simp [changed,Ne.symm (pair_ne_node _ _)]
      have accepted : Holds mode s changed := by
        refine ⟨⟨(stays 0).trans model.1.1,(stays n).trans model.1.2⟩,fun j c hit => ?_⟩
        obtain ⟨pin,edge⟩ := model.2 j c hit
        refine ⟨?_,?_⟩
        · by_cases same : j = i
          · subst j
            have different : c ≠ b := fun h => absent (h ▸ hit)
            have sign : c = !b := by cases c <;> cases b <;> simp_all
            simp [changed,sign]
          · have off : pairName j ≠ pairName i := fun eq => same (Fin.ext (pair_injective eq))
            simpa [changed,off] using pin
        · simpa only [link_eval,stays] using edge
      have bad := (implication changed accepted).2 i b used |>.1
      cases b <;> simp [changed] at bad
    · exact Or.inl yes
  · rintro (none | sub) a accepted
    · exact (none ((feasible_exact positive mode s).mpr ⟨a,accepted⟩)).elim
    · exact ⟨accepted.1,fun i b used => accepted.2 i b (sub i b used)⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardHidden
