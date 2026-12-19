import ResidualTerminalRescue
import ResidualPhaseProfiles
import Mathlib.Data.Nat.Pairing

/-! Singleton factors still permit a cubic optimal clause cost after pair elimination. -/
namespace CanonicalResidual.PhaseProfileBudget

open Cslib.Logic.PL

def cell {n : Nat} (i : Fin 3 × Fin n) : Nat := 2 + Nat.pair i.1.val i.2.val

theorem cell_injective (n : Nat) : Function.Injective (cell (n := n)) := by
  intro x y same
  obtain ⟨color,index⟩ := Nat.pair_eq_pair.mp (Nat.add_left_cancel same)
  exact Prod.ext (Fin.ext color) (Fin.ext index)

theorem cell_away {n : Nat} (i : Fin 3 × Fin n) : cell i ≠ 0 ∧ cell i ≠ 1 := by
  unfold cell
  omega

def ZeroColor (n : Nat) (c : Fin 3) (a : Nat → Bool) : Prop :=
  ∀ i : Fin n, a (cell (c,i)) = false

def Relation (n : Nat) (a : Nat → Bool) : Prop := ∃ c, ZeroColor n c a

def guarded (n : Nat) (c : Fin 3) (x y : Bool) : CNF Nat :=
  (List.finRange n).map fun i => [(0,!x),(1,!y),(cell (c,i),false)]

def family (n : Nat) : CNF Nat :=
  [(0,false),(1,false)] :: (guarded n 0 false false ++ guarded n 1 false true ++ guarded n 2 true false)

private theorem guarded_eval (n : Nat) (c : Fin 3) (x y : Bool) (a : Nat → Bool) :
    (guarded n c x y).eval a = true ↔ (a 0 = x ∧ a 1 = y → ZeroColor n c a) := by
  cases hx : a 0 <;> cases hy : a 1 <;> cases x <;> cases y <;>
    simp [guarded,ZeroColor,CNF.eval_map_eq_true_iff,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy]

private def phaseCondition (n : Nat) (x y : Bool) (a : Nat → Bool) : Prop :=
  match x,y with
  | false,false => ZeroColor n 0 a
  | false,true => ZeroColor n 1 a
  | true,false => ZeroColor n 2 a
  | true,true => False

private theorem family_eval (n : Nat) (a : Nat → Bool) :
    (family n).eval a = true ↔ phaseCondition n (a 0) (a 1) a := by
  cases hx : a 0 <;> cases hy : a 1 <;>
    simp [family,phaseCondition,CNF.eval_cons,CNF.eval_append,Clause.eval_cons,Clause.eval_nil,
      Literal.eval,guarded_eval,hx,hy]

theorem project_relation (n : Nat) (a : Nat → Bool) :
    (PairProjection.project (family n,(0,1))).eval a = true ↔ Relation n a := by
  rw [PairProjection.project_exact]
  change (∃ b : Nat → Bool, (∀ v, v ≠ 0 → v ≠ 1 → b v = a v) ∧ (family n).eval b = true) ↔ _
  constructor
  · rintro ⟨b,agree,ok⟩
    have lift (c : Fin 3) (h : ZeroColor n c b) : Relation n a :=
      ⟨c,fun i => (agree _ (cell_away (c,i)).1 (cell_away (c,i)).2).symm.trans (h i)⟩
    have condition := (family_eval n b).mp ok
    cases hx : b 0 <;> cases hy : b 1
    · exact lift 0 (by simpa only [hx,hy,phaseCondition] using condition)
    · exact lift 1 (by simpa only [hx,hy,phaseCondition] using condition)
    · exact lift 2 (by simpa only [hx,hy,phaseCondition] using condition)
    · simp only [hx,hy,phaseCondition] at condition
  · rintro ⟨c,zero⟩
    let b (v : Nat) := if v = 0 then c.val == 2 else if v = 1 then c.val == 1 else a v
    have agrees : ∀ v, v ≠ 0 → v ≠ 1 → b v = a v := by
      intro v h₀ h₁
      simp [b,h₀,h₁]
    have lifts : ZeroColor n c b := fun i =>
      (agrees _ (cell_away (c,i)).1 (cell_away (c,i)).2).trans (zero i)
    refine ⟨b,agrees,(family_eval n b).mpr ?_⟩
    fin_cases c <;> simpa [b,phaseCondition] using lifts

def rejection {n : Nat} (choice : Fin 3 → Fin n) (v : Nat) : Bool :=
  decide (∃ c : Fin 3, cell (c,choice c) = v)

theorem rejection_misses {n : Nat} (choice : Fin 3 → Fin n) : ¬ Relation n (rejection choice) := by
  rintro ⟨c,h⟩
  have lit : rejection choice (cell (c,choice c)) = true := by
    exact decide_eq_true ⟨c,rfl⟩
  rw [h (choice c)] at lit
  contradiction

theorem true_at_cell {n : Nat} {choice : Fin 3 → Fin n} {c : Fin 3} {i : Fin n}
    (hit : rejection choice (cell (c,i)) = true) : choice c = i := by
  obtain ⟨d,seen⟩ := of_decide_eq_true hit
  obtain ⟨rfl,same⟩ := Prod.mk.inj (cell_injective n seen)
  exact same

theorem exact_count_lower (n : Nat) (g : CNF Nat)
    (exactForm : ∀ a, g.eval a = true ↔ Relation n a) : n ^ 3 ≤ g.length := by
  classical
  have separated (x y : Fin 3 → Fin n) (distinct : x ≠ y) :
      ∃ a, g.eval a = true ∧ ∀ v, rejection x v = rejection y v → a v = rejection x v := by
    let a (v : Nat) := rejection x v && rejection y v
    have diff : ∃ c, x c ≠ y c := by
      by_contra misses
      exact distinct (funext fun c => not_not.mp (fun h => misses ⟨c,h⟩))
    obtain ⟨c,apart⟩ := diff
    have zero : ZeroColor n c a := by
      intro i
      apply Bool.eq_false_iff.mpr
      intro hit
      have bits : rejection x (cell (c,i)) = true ∧ rejection y (cell (c,i)) = true := by
        simpa only [a,Bool.and_eq_true] using hit
      obtain ⟨left,right⟩ := bits
      exact apart ((true_at_cell left).trans (true_at_cell right).symm)
    exact ⟨a,(exactForm a).mpr ⟨c,zero⟩,fun v agree => by simp [a,← agree]⟩
  have lower := TerminalWitness.clause_count_of_separated_rejections
    (Finset.univ : Finset (Fin 3 → Fin n)) g rejection
    (fun i _ => Bool.eq_false_iff.mpr fun h => rejection_misses i ((exactForm _).mp h))
    (fun i _ j _ apart => separated i j apart)
  simpa using lower

def productSummary (n : Nat) : CNF Nat :=
  ((List.finRange n).product ((List.finRange n).product (List.finRange n))).map
    fun i => [(cell (0,i.1),false),(cell (1,i.2.1),false),(cell (2,i.2.2),false)]

theorem product_exact (n : Nat) (a : Nat → Bool) :
    (productSummary n).eval a = true ↔ Relation n a := by
  classical
  have eval : (productSummary n).eval a = true ↔ ∀ i j k : Fin n,
      a (cell (0,i)) = false ∨ a (cell (1,j)) = false ∨ a (cell (2,k)) = false := by
    simp [productSummary,CNF.eval_map_eq_true_iff,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  rw [eval]
  constructor
  · intro all
    by_contra absent
    have missed (c : Fin 3) : ∃ i : Fin n, a (cell (c,i)) ≠ false := by
      change ¬ (∃ c, ZeroColor n c a) at absent
      exact not_forall.mp fun yes => absent ⟨c,yes⟩
    obtain ⟨i,hi⟩ := missed 0
    obtain ⟨j,hj⟩ := missed 1
    obtain ⟨k,hk⟩ := missed 2
    exact (all i j k).elim hi (Or.elim · hj hk)
  · rintro ⟨c,zero⟩ i j k
    fin_cases c
    · exact .inl (zero i)
    · exact .inr (.inl (zero j))
    · exact .inr (.inr (zero k))

theorem product_count (n : Nat) : (productSummary n).length = n ^ 3 := by
  have size {A B : Type} (xs : List A) (ys : List B) :
      (xs.product ys).length = xs.length * ys.length := List.length_product xs ys
  simp only [productSummary,List.length_map,size,List.length_finRange,pow_succ,pow_zero,
    Nat.one_mul,Nat.mul_assoc]

theorem product_width (n : Nat) : ∀ r ∈ productSummary n, List.length r = 3 := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem family_local (n : Nat) : PairProjection.localRows (family n,(0,1)) = family n := by
  apply List.filter_eq_self.mpr
  intro r hr
  simp only [family,List.mem_cons,List.mem_append,guarded,List.mem_map] at hr
  rcases hr with rfl | ((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩) <;> rfl

theorem family_width (n : Nat) : ∀ r ∈ family n, List.length r ≤ 3 := by
  intro r hr
  simp only [family,List.mem_cons,List.mem_append,guarded,List.mem_map] at hr
  rcases hr with rfl | ((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩) <;> simp

theorem phases_unary (n : Nat) (x y : Bool) :
    ∀ r ∈ PairProjection.phase (family n,(0,1)) x y, List.length r ≤ 1 := by
  intro r hr
  rw [PairProjection.phase,family_local] at hr
  obtain ⟨u,hu,absentY,rfl⟩ := CNF.mem_restrict.mp hr
  obtain ⟨v,hv,absentX,rfl⟩ := CNF.mem_restrict.mp hu
  simp only [family,List.mem_cons,List.mem_append,guarded,List.mem_map] at hv
  rcases hv with rfl | ((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩)
  · cases x <;> cases y <;> simp_all
  · have apart := cell_away ((0 : Fin 3),i)
    cases x <;> cases y <;> simp_all [apart.1,apart.2]
  · have apart := cell_away ((1 : Fin 3),i)
    cases x <;> cases y <;> simp_all [apart.1,apart.2]
  · have apart := cell_away ((2 : Fin 3),i)
    cases x <;> cases y <;> simp_all [apart.1,apart.2]

theorem family_budget (n : Nat) :
    (PairProjection.localRows (family n,(0,1))).length = 3*n + 1 := by
  rw [family_local]
  simp [family,guarded]
  omega

/-- Exact 3-CNF exists, but a clause-nonincreasing direct projection is impossible. -/
theorem budget_obstruction (n : Nat) (two : 2 ≤ n) (g : CNF Nat)
    (exactForm : ∀ a, g.eval a = true ↔ (PairProjection.project (family n,(0,1))).eval a = true) :
    (PairProjection.localRows (family n,(0,1))).length < g.length := by
  have bound := exact_count_lower n g (fun a => (exactForm a).trans (project_relation n a))
  have sq : 4 ≤ n ^ 2 := by nlinarith
  have cube : 4 * n ≤ n ^ 3 := by
    rw [show n ^ 3 = n ^ 2 * n from by rw [pow_succ]]
    exact Nat.mul_le_mul_right n sq
  rw [family_budget]
  omega

end CanonicalResidual.PhaseProfileBudget

namespace CanonicalResidual.PhaseProfiles

open Cslib.Logic.PL

private def veto {J : Type} (_ : Unit) (p v : J → Bool) : Prop := v ≠ p

theorem fewer_veto_factors_universal {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (few : Fintype.card I < Fintype.card (J → Bool)) (a : I × J → Bool) :
    Models (fun _ : I => ()) veto a := by
  classical
  let pattern (i : I) (j : J) := a (i,j)
  let used := (Finset.univ : Finset I).image pattern
  have small : used.card < (Finset.univ : Finset (J → Bool)).card :=
    (Finset.card_image_le.trans_lt (by simpa using few))
  obtain ⟨p,_,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  exact ⟨p,fun i eq => missing (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)⟩

/-- With one possible veto per phase, the last copy can change the answer. -/
theorem veto_cap_sharp {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (w : Nat)
    (small : w < Fintype.card (J → Bool)) :
    ¬ ∃ g : CNF ((J → Bool) × J), (∀ r ∈ g, r.length ≤ w) ∧
      ∀ a, g.eval a = true ↔ Models (fun _ : J → Bool => ()) veto a := by
  classical
  let a (x : (J → Bool) × J) := x.1 x.2
  intro repr
  have missing : ¬ Models (fun _ : J → Bool => ()) veto a := by
    rintro ⟨p,good⟩
    exact good p rfl
  apply missing
  apply (exact_width_iff_closed w _).mp repr a
  intro test cap
  let visited := test.image Prod.fst
  have size : visited.card < (Finset.univ : Finset (J → Bool)).card := by
    simpa using Finset.card_image_le.trans_lt (cap.trans_lt small)
  obtain ⟨p,_,avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  let b (x : (J → Bool) × J) := if x.1 = p then !x.1 x.2 else x.1 x.2
  refine ⟨b,⟨p,fun i => ?_⟩,fun x hx => ?_⟩
  · change (fun j => b (i,j)) ≠ p
    by_cases eq : i = p
    · subst i
      intro impossible
      obtain ⟨j⟩ := ‹Nonempty J›
      have bit := congrFun impossible j
      cases val : p j <;> simp [b,val] at bit
    · simp [b,eq]
  · have diff : x.1 ≠ p := fun same => avoid (same ▸ Finset.mem_image_of_mem Prod.fst hx)
    simp [a,b,diff]

end CanonicalResidual.PhaseProfiles

#print axioms CanonicalResidual.PhaseProfileBudget.product_exact
#print axioms CanonicalResidual.PhaseProfileBudget.budget_obstruction
#print axioms CanonicalResidual.PhaseProfiles.veto_cap_sharp
