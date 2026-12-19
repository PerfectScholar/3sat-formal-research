import ResidualScopeGuardWitnessCoverNative
import ResidualNAEChainProjection

/-! The signed two-group star can be projected without generating mixed-anchor resolvents. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar

open Cslib.Logic.PL
open NAEChain (negate pair)

abbrev Lit := Literal Nat
abbrev Boundary := Lit × (Clause Nat × Clause Nat)

def emits (a l r : Lit) : CNF Nat := pair [a,l,r]

def source (pivot : Nat) (a : Lit) (left right : Clause Nat) : CNF Nat :=
  left.flatMap (emits (pivot,true) a) ++
    right.flatMap (fun r => emits (pivot,true) (negate a) (negate r))

def summary (a : Lit) (left right : Clause Nat) : CNF Nat :=
  left.flatMap (fun l => right.flatMap (emits a l))

def fitsCap (p : Boundary × Nat) : Bool := decide (2 * p.1.2.1.length * p.1.2.2.length ≤ p.2)

def capped (p : Boundary × Nat) : Option (CNF Nat) :=
  if fitsCap p then some (summary p.1.1 p.1.2.1 p.1.2.2) else none

def evalSides (ls rs : Clause Nat) (trueNames : List Nat) (anchorBit : Bool) : Bool :=
  let value (l : Lit) := l.eval (fun v => trueNames.contains v)
  (ls.all fun l => value l != anchorBit) || (rs.all fun r => value r != anchorBit)

def evalFiber (p : Boundary × List Nat) : Bool :=
  evalSides p.1.2.1 p.1.2.2 p.2 (p.1.1.eval (fun v => p.2.contains v))

def Nonmono (x y z : Bool) : Prop := x ≠ y ∨ x ≠ z

private theorem neg_eval (x : Nat → Bool) (l : Lit) : (negate l).eval x = !(l.eval x) := by
  rcases l with ⟨v,s⟩
  cases s <;> cases h : x v <;> simp [negate,Literal.eval,h]

private theorem positive_eval (x : Nat → Bool) (v : Nat) : Literal.eval x (v,true) = x v := by
  simp [Literal.eval]

theorem emits_exact (a l r : Lit) (x : Nat → Bool) :
    (emits a l r).eval x = true ↔ Nonmono (a.eval x) (l.eval x) (r.eval x) := by
  simp only [emits,pair,CNF.eval_cons,CNF.eval_nil,List.map_cons,List.map_nil,Clause.eval_cons,
    Clause.eval_nil,Bool.and_true,Bool.or_false,neg_eval]
  cases a.eval x <;> cases l.eval x <;> cases r.eval x <;> simp [Nonmono]

private theorem flatMap_eval {A : Type} (xs : List A) (emit : A → CNF Nat) (x : Nat → Bool) :
    CNF.eval x (xs.flatMap emit) = true ↔ ∀ a ∈ xs, (emit a).eval x = true := by
  simp only [CNF.eval_eq_true_iff, List.mem_flatMap]
  constructor
  · exact fun all a ha c hc => all c ⟨a,ha,hc⟩
  · rintro all c ⟨a,ha,hc⟩
    exact all a ha c hc

theorem source_eval (p : Nat) (a : Lit) (ls rs : Clause Nat) (x : Nat → Bool) :
    (source p a ls rs).eval x = true ↔
      (x p ≠ a.eval x ∨ ∀ l ∈ ls, l.eval x ≠ a.eval x) ∧
        (x p = a.eval x ∨ ∀ r ∈ rs, r.eval x ≠ a.eval x) := by
  simp only [source,CNF.eval_append,Bool.and_eq_true,flatMap_eval,emits_exact,positive_eval,neg_eval,Nonmono]
  cases x p <;> cases a.eval x <;> simp

theorem summary_eval (a : Lit) (ls rs : Clause Nat) (x : Nat → Bool) :
    (summary a ls rs).eval x = true ↔
      (∀ l ∈ ls, l.eval x ≠ a.eval x) ∨ (∀ r ∈ rs, r.eval x ≠ a.eval x) := by
  classical
  simp only [summary,flatMap_eval,emits_exact,Nonmono]
  constructor
  · intro yes
    by_cases lOK : ∀ l ∈ ls, l.eval x ≠ a.eval x
    · exact Or.inl lOK
    · push Not at lOK
      obtain ⟨l,hl,eq⟩ := lOK
      exact Or.inr (fun r hr => Ne.symm ((yes l hl r hr).resolve_left (fun no => no eq.symm)))
  · rintro (left | right) l hl r hr
    · exact Or.inl (left l hl).symm
    · exact Or.inr (right r hr).symm

theorem exact_projection (p : Nat) (a : Lit) (ls rs : Clause Nat)
    (anchorAway : a.1 ≠ p) (leftAway : ∀ l ∈ ls, l.1 ≠ p) (rightAway : ∀ r ∈ rs, r.1 ≠ p)
    (x : Nat → Bool) :
    (summary a ls rs).eval x = true ↔ ∃ bit : Bool, (source p a ls rs).eval (Function.update x p bit) = true := by
  have same (bit : Bool) (l : Lit) (away : l.1 ≠ p) : l.eval (Function.update x p bit) = l.eval x := by
    rw [Literal.eval, Literal.eval, Function.update_of_ne away]
  have changed (bit : Bool) := source_eval p a ls rs (Function.update x p bit)
  simp only [Function.update_self, same _ _ anchorAway] at changed
  have branches (b : Bool) : (source p a ls rs).eval (Function.update x p b) = true ↔
      (b ≠ a.eval x ∨ ∀ l ∈ ls, l.eval x ≠ a.eval x) ∧
        (b = a.eval x ∨ ∀ r ∈ rs, r.eval x ≠ a.eval x) := by
    rw [changed]
    simp only [show (∀ l ∈ ls, Literal.eval (Function.update x p b) l ≠ Literal.eval x a) ↔
        ∀ l ∈ ls, l.eval x ≠ a.eval x from forall_congr' fun l => forall_congr' fun h => by rw [same b l (leftAway l h)],
      show (∀ r ∈ rs, Literal.eval (Function.update x p b) r ≠ Literal.eval x a) ↔
        ∀ r ∈ rs, r.eval x ≠ a.eval x from forall_congr' fun r => forall_congr' fun h => by rw [same b r (rightAway r h)]]
  rw [summary_eval]
  simp only [branches,Bool.exists_bool]
  cases a.eval x <;> simp [or_comm]

theorem evalFiber_exact (p : Boundary × List Nat) : evalFiber p =
    (summary p.1.1 p.1.2.1 p.1.2.2).eval (fun v => p.2.contains v) := by
  apply Bool.eq_iff_iff.mpr
  rw [summary_eval]
  simp [evalFiber,evalSides,Bool.or_eq_true,List.all_eq_true]

theorem source_length (p : Nat) (a : Lit) (ls rs : Clause Nat) :
    (source p a ls rs).length = 2 * (ls.length + rs.length) := by
  simp [source,emits,pair,List.length_flatMap,Nat.mul_comm]
  omega

theorem summary_length (a : Lit) (ls rs : Clause Nat) :
    (summary a ls rs).length = 2 * ls.length * rs.length := by
  have inner (l : Lit) : (List.flatMap (emits a l) rs).length = 2 * rs.length := by
    simp [emits,pair,List.length_flatMap,Nat.mul_comm]
  simp only [summary,List.length_flatMap,inner]
  simp [List.map_const', Nat.mul_comm, Nat.mul_left_comm]

theorem summary_width (a : Lit) (ls rs : Clause Nat) : ∀ c ∈ summary a ls rs, c.length = 3 := by
  intro c hc
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hc
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hl
  simp only [emits,pair,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> rfl

theorem capped_spec {p : Boundary × Nat} {g : CNF Nat} : capped p = some g ↔
    g = summary p.1.1 p.1.2.1 p.1.2.2 ∧ g.length ≤ p.2 := by
  unfold capped fitsCap
  rw [← summary_length p.1.1 p.1.2.1 p.1.2.2]
  split <;> simp_all [eq_comm]

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar
