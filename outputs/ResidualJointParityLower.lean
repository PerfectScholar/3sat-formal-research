import ResidualJointParityFixed
import ResidualPaddedSelector
import Mathlib.Data.Fintype.BigOperators

/-! A linear-size guarded parity system whose exterior projection requires exponentially many CNF clauses. -/
namespace CanonicalResidual.PhaseJoin.JointParityLower

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open Cofactor.HornBlock (assemble agreement)
open AffineRows (Eqn Equations)
open AffineDenialFusion (Query)
open AffinePropagationBarrier.Padded (prefixParity prefix_one)

def selector (i : Nat) (right : Bool) : Nat := 4*i + if right then 1 else 0
def visible (i : Nat) (right : Bool) : Nat := 4*i + if right then 3 else 2

def names (n : Nat) : List Nat := (List.range n).flatMap fun i => [selector i false,selector i true]
def terminal (n : Nat) (right : Bool) : Eqn := ⟨(List.range n).map fun i => selector i right,true⟩
def bridge (i : Nat) : Eqn := ⟨[selector i false,selector i true],false⟩
def edge (i : Nat) (right : Bool) : Clause Nat := [(selector i right,false),(visible i right,true)]

def family (n : Nat) : Query :=
  (terminal n false :: terminal n true :: (List.range n).map bridge,
    (List.range n).flatMap fun i => [edge i false,edge i true])

theorem counts (n : Nat) : (family n).1.length = n+2 ∧ (family n).2.length = 2*n := by
  have count (ns : List Nat) : (ns.flatMap fun i => [edge i false,edge i true]).length = 2*ns.length := by
    induction ns with
    | nil => rfl
    | cons i is ih => simp [ih]; omega
  simp [family,count]

def passes (n : Nat) (a : Assignment) : Prop := ∃ i<n, a (visible i false) = true ∧ a (visible i true) = true

private theorem selector_scope {n i : Nat} (hi : i<n) (right : Bool) : selector i right ∈ names n := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  cases right <;> simp

private theorem visible_scope (n i : Nat) (right : Bool) : visible i right ∉ names n := by
  intro h
  obtain ⟨j,_,same⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at same
  cases right <;> rcases same with a | a <;> simp [visible,selector] at a <;> omega

private theorem selector_div (i : Nat) (right : Bool) : selector i right /4 = i := by
  cases right
  · simp [selector]
  · simp [selector]
    omega

private theorem bridge_exact (i : Nat) (a : Assignment) : (bridge i).Holds a ↔ a (selector i false) = a (selector i true) := by
  have bits (x y : Bool) : x+(y+0) = false ↔ x=y := by cases x <;> cases y <;> decide
  exact bits _ _

private theorem edge_exact (i : Nat) (right : Bool) (a : Assignment) : (edge i right).eval a = true ↔
    a (selector i right) = true → a (visible i right) = true := by
  cases h : a (selector i right) <;> simp [edge,Clause.eval_cons,Literal.eval,h]

private theorem terminal_exact (n : Nat) (side : Bool) (a : Assignment) : (terminal n side).Holds a ↔
    prefixParity (a ∘ (fun i => selector i side)) n = true := by
  have accumulate (k : Nat) : ((List.range k).map (fun i => a (selector i side))).sum =
      prefixParity (a ∘ (fun i => selector i side)) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.range_succ,ih,prefixParity,Function.comp_apply]
  unfold terminal AffineEquation.Holds
  rw [List.map_map]
  change ((List.range n).map (fun i => a (selector i side))).sum = true ↔ _
  rw [accumulate n]

private theorem no_active_prefix {a : Nat → Bool} (k : Nat) (off : ∀ j<k, a j = false) : prefixParity a k = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixParity,ih (fun j hj => off j (by omega)),off k (by omega)]
    rfl

theorem family_projection (n : Nat) (a : Assignment) :
    (∃ b : Assignment, AgreesOutside (names n) b a ∧ AffineUnitPropagation.Holds (family n) b) ↔ passes n a := by
  constructor
  · rintro ⟨b,same,H,K⟩
    have left := (terminal_exact n false b).mp (H _ List.mem_cons_self)
    obtain ⟨i,hi,on⟩ : ∃ i<n, b (selector i false) = true := by
      by_contra absent
      push Not at absent
      have zero := no_active_prefix n (fun i hi => Bool.eq_false_of_not_eq_true (absent i hi))
      exact Bool.noConfusion (zero.symm.trans left)
    have bridgeIn : bridge i ∈ (family n).1 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_range.mpr hi)))
    have hop := (bridge_exact i b).mp (H _ bridgeIn)
    have stored (r : Bool) : edge i r ∈ (family n).2 := by
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_range.mpr hi,?_⟩
      cases r <;> simp
    have activePort (r : Bool) (enabled : b (selector i r) = true) : a (visible i r) = true :=
      (same _ (visible_scope n i r)).symm.trans ((edge_exact i r b).mp ((CNF.eval_eq_true_iff ..).mp K _ (stored r)) enabled)
    exact ⟨i,hi,activePort false on,activePort true (hop.symm.trans on)⟩
  · rintro ⟨i,hi,L,R⟩
    let b := assemble (names n) a (fun v => decide (v/4=i))
    have same : AgreesOutside (names n) b a := agreement (names n) a _
    have val (j : Nat) (hj : j<n) (r : Bool) : b (selector j r) = decide (j=i) := by
      simp [b,assemble,selector_scope hj,selector_div]
    have terminals (r : Bool) : (terminal n r).Holds b := by
      apply (terminal_exact n r b).mpr
      have before (m : Nat) (cap : m≤n) : prefixParity (b ∘ (fun j => selector j r)) m =
          prefixParity (fun j => decide (j=i)) m := by
        induction m with
        | zero => rfl
        | succ m ih => rw [prefixParity,prefixParity,ih (by omega),Function.comp_apply,val _ (by omega)]
      rw [before n le_rfl]
      have bits : (fun j => decide (j=i)) = (fun j => if j=i then true else false) := by
        funext j
        by_cases h : j=i <;> simp [h]
      rw [bits,prefix_one,ite_eq_left hi]
    refine ⟨b,same,?_,?_⟩
    · intro e he
      simp only [family,List.mem_cons,List.mem_map,List.mem_range] at he
      rcases he with rfl | rfl | ⟨j,hj,rfl⟩
      · exact terminals false
      · exact terminals true
      · exact (bridge_exact j b).mpr ((val j hj false).trans (val j hj true).symm)
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      obtain ⟨j,hj,choose⟩ := List.mem_flatMap.mp hc
      have port (r : Bool) : (edge j r).eval b = true := by
        apply (edge_exact j r b).mpr
        intro on
        have index : j=i := of_decide_eq_true ((val j (List.mem_range.mp hj) r).symm.trans on)
        subst j
        rw [same _ (visible_scope n i r)]
        cases r
        · exact L
        · exact R
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choose
      rcases choose with rfl | rfl
      · exact port false
      · exact port true

private def bad {n : Nat} (s : Fin n → Bool) : Assignment := fun v =>
  if h : v/4<n then
    if v%4=2 then s ⟨v/4,h⟩ else if v%4=3 then !(s ⟨v/4,h⟩) else false
  else false

private theorem bad_left {n : Nat} (s : Fin n → Bool) (i : Fin n) : bad s (visible i false) = s i := by
  have div : visible i false /4 = i := by simp [visible]; omega
  have mode : visible i false %4 = 2 := by simp [visible]
  simp [bad,div,mode,i.isLt]

private theorem bad_right {n : Nat} (s : Fin n → Bool) (i : Fin n) : bad s (visible i true) = !s i := by
  have div : visible i true /4 = i := by simp [visible]; omega
  have mode : visible i true %4 = 3 := by simp [visible]
  simp [bad,div,mode,i.isLt]

private theorem bad_fails {n : Nat} (s : Fin n → Bool) : ¬ passes n (bad s) := by
  rintro ⟨i,hi,L,R⟩
  let j : Fin n := ⟨i,hi⟩
  have a := (bad_left s j).symm.trans L
  have b := (bad_right s j).symm.trans R
  rw [a] at b
  cases b

private theorem join_passes {n : Nat} {s t : Fin n → Bool} (different : s ≠ t) :
    passes n (fun v => bad s v || bad t v) := by
  classical
  have differs : ∃ i, s i ≠ t i := by
    by_contra no
    push Not at no
    exact different (funext no)
  obtain ⟨i,delta⟩ := differs
  refine ⟨i,i.isLt,?_,?_⟩
  · change (bad s (visible i false) || bad t (visible i false)) = true
    rw [bad_left, bad_left]
    cases h : s i <;> cases k : t i <;> simp [h,k] at delta ⊢
  · change (bad s (visible i true) || bad t (visible i true)) = true
    rw [bad_right, bad_right]
    cases h : s i <;> cases k : t i <;> simp [h,k] at delta ⊢

private theorem join_fails_clause {c : Clause Nat} {a b : Assignment} (left : c.eval a = false) (right : c.eval b = false) :
    c.eval (fun v => a v || b v) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have missA : a l.1 ≠ l.2 := fun hit => Bool.noConfusion (((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,hit⟩).symm.trans left)
  have missB : b l.1 ≠ l.2 := fun hit => Bool.noConfusion (((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,hit⟩).symm.trans right)
  change (a l.1 || b l.1) = l.2 at ok
  cases h : a l.1 <;> cases k : b l.1 <;> cases r : l.2 <;> simp [h,k,r] at missA missB ok

theorem cnf_lower (n : Nat) (f : CNF Nat) (exactOn : ∀ a : Assignment, f.eval a = true ↔ passes n a) :
    2^n ≤ f.length := by
  classical
  have rejects (s : Fin n → Bool) : ∃ i : Fin f.length, (f.get i).eval (bad s) = false := by
    have no := mt (exactOn (bad s)).mp (bad_fails s)
    have hit := mt (CNF.eval_eq_true_iff (bad s) f).mpr no
    push Not at hit
    obtain ⟨c,hc,value⟩ := hit
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨⟨j,hj⟩,Bool.eq_false_of_not_eq_true value⟩
  let pick (s : Fin n → Bool) := Classical.choose (rejects s)
  have pickFails (s : Fin n → Bool) : (f.get (pick s)).eval (bad s) = false := Classical.choose_spec (rejects s)
  have inj : Function.Injective pick := by
    intro s t same
    by_contra distinct
    have left := pickFails s
    have right : (f.get (pick s)).eval (bad t) = false := by rw [congrArg f.get same]; exact pickFails t
    have negative := join_fails_clause left right
    have affirmed := (exactOn _).mpr (join_passes distinct)
    have positive := (CNF.eval_eq_true_iff ..).mp affirmed _ (List.getElem_mem (pick s).isLt)
    exact Bool.noConfusion (negative.symm.trans positive)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective pick inj

theorem projection_cnf_lower (n : Nat) (f : CNF Nat)
    (exactOn : ∀ a : Assignment, f.eval a = true ↔
      ∃ b : Assignment, AgreesOutside (names n) b a ∧ AffineUnitPropagation.Holds (family n) b) :
    2^n ≤ f.length := cnf_lower n f (fun a => (exactOn a).trans (family_projection n a))

end CanonicalResidual.PhaseJoin.JointParityLower

#print axioms CanonicalResidual.PhaseJoin.JointParityLower.family_projection
#print axioms CanonicalResidual.PhaseJoin.JointParityLower.projection_cnf_lower
