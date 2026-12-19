import ResidualGuardedLayerBankBranchPortTernary
import BinaryCoreBarrier

/-! A separate width-two relaxation of each distinct-name ternary veto
conveys no boundary information, even with existential auxiliary names. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary

open Cslib.Logic.PL
open BoundaryStates (MajorityClosed majority)
open GuardedCoreProjection (Projects)

set_option maxHeartbeats 1300000

private theorem by_one_literal (a : Assignment) {l : Literal Nat} {r : Clause Nat} (used : l ∈ r) :
    r.eval (patched a l) = true :=
  (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [patched]⟩

private theorem patch_majority (a : Assignment) {l m n : Literal Nat}
    (lm : l.1 ≠ m.1) (ln : l.1 ≠ n.1) (mn : m.1 ≠ n.1) :
    (fun v => majority (patched a l v) (patched a m v) (patched a n v)) = a := by
  funext v
  have unchanged (p : Literal Nat) (off : v ≠ p.1) : patched a p v = a v :=
    Function.update_of_ne off ..
  have on (p : Literal Nat) (eq : v = p.1) : patched a p v = p.2 := by simp [patched,eq]
  by_cases left : v = l.1
  · have mid : v ≠ m.1 := fun h => lm (left.symm.trans h)
    have right : v ≠ n.1 := fun h => ln (left.symm.trans h)
    rw [on _ left,unchanged _ mid,unchanged _ right]
    cases a v <;> simp [majority]
  · by_cases mid : v = m.1
    · have right : v ≠ n.1 := fun h => mn (mid.symm.trans h)
      rw [unchanged _ left,on _ mid,unchanged _ right]
      cases a v <;> simp [majority]
    · by_cases right : v = n.1
      · rw [unchanged _ left,unchanged _ mid,on _ right]
        cases a v <;> simp [majority]
      · rw [unchanged _ left,unchanged _ mid,unchanged _ right]
        cases a v <;> rfl

theorem majority_envelope {r : Clause Nat} (width : r.length = 3) (distinct : (r.map Prod.fst).Nodup)
    {R : Assignment → Prop} (closed : MajorityClosed R) (includes : ∀ a,r.eval a = true → R a) :
    ∀ a,R a := by
  intro a
  obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp width
  have lm : l.1 ≠ m.1 := fun h => by simp [h] at distinct
  have ln : l.1 ≠ n.1 := fun h => by simp [h] at distinct
  have mn : m.1 ≠ n.1 := fun h => by simp [h] at distinct
  have good := closed _ _ _ (includes _ (by_one_literal a (l := l) (by simp)))
    (includes _ (by_one_literal a (l := m) (by simp))) (includes _ (by_one_literal a (l := n) (by simp)))
  rwa [patch_majority _ lm ln mn] at good

theorem binary_relaxation_trivial {r : Clause Nat} (width : r.length = 3) (distinct : (r.map Prod.fst).Nodup)
    (g : CNF Nat) (names : Names) (short : Binary g)
    (sound : ∀ a,r.eval a = true → Projects g names a) : ∀ a,Projects g names a :=
  majority_envelope width distinct (BinaryCoreSummary.projected_majority g names short) sound

theorem no_exact_binary {r : Clause Nat} (width : r.length = 3) (distinct : (r.map Prod.fst).Nodup)
    (g : CNF Nat) (names : Names) (short : Binary g) :
    ¬ ∀ a,r.eval a = true ↔ Projects g names a := by
  intro exactness
  have all := binary_relaxation_trivial width distinct g names short (fun a => (exactness a).mp)
  have wrong := (exactness _).mpr (all (falsifier r))
  rw [falsifier_rejects distinct] at wrong
  exact Bool.false_ne_true wrong

theorem independent_binary_relaxations {f : CNF Nat} (rows : ∀ r ∈ f,r.length = 3 ∧ (r.map Prod.fst).Nodup)
    (summarize : Clause Nat → CNF Nat) (visible : Clause Nat → Names)
    (narrow : ∀ r ∈ f,Binary (summarize r))
    (sound : ∀ r ∈ f,∀ a,r.eval a = true → Projects (summarize r) (visible r) a) :
    ∀ a r,r ∈ f → Projects (summarize r) (visible r) a := by
  intro a r used
  obtain ⟨width,distinct⟩ := rows r used
  exact binary_relaxation_trivial width distinct _ _ (narrow r used) (sound r used) a

theorem pair_resolvent (l m n : Literal Nat) (a : Assignment) :
    Clause.eval a [l,m,n] = true ∧ Clause.eval a [l,m,opposite n] = true ↔
      Clause.eval a [l,m] = true := by
  have opp : (opposite n).eval a = !(n.eval a) := by
    rcases n with ⟨v,s⟩
    cases s <;> cases h : a v <;> simp [opposite,Literal.eval,h]
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,opp]
  cases l.eval a <;> cases m.eval a <;> cases n.eval a <;> decide

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary
