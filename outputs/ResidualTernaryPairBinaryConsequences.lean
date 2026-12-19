import ResidualBoundedInputResolution

/-! Over two distinct-name ternary clauses and an empty background, each
falsifiable implied short clause is exactly a one-pivot resolvent. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs

open Cslib.Logic.PL
open CanonicalResidual.BoundedInputResolution (opposite without)
open CanonicalResidual.SemanticSupport.ParityCatalog (clause_eval_perm)

set_option maxHeartbeats 740000

private theorem opposite_twice (l : Literal Nat) : opposite (opposite l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem opposite_injective : Function.Injective opposite := by
  intro a b same
  have back := congrArg opposite same
  rwa [opposite_twice,opposite_twice] at back

theorem without_size {r : Clause Nat} (shape : r.IsExactThreeDistinct)
    {l : Literal Nat} (used : l ∈ r) : (without l r).length = 2 := by
  have nd := shape.2.of_map Prod.fst
  rw [without,← nd.erase_eq_filter l,List.length_erase_of_mem used,shape.1]

theorem without_names {r : Clause Nat} (shape : r.IsExactThreeDistinct) (l : Literal Nat) :
    ((without l r).map Prod.fst).Nodup := by
  exact (shape.2.sublist ((List.filter_sublist (l := r) (p := (· != l))).map Prod.fst))

theorem without_avoids {r : Clause Nat} (shape : r.IsExactThreeDistinct)
    {l : Literal Nat} (used : l ∈ r) {m : Literal Nat} (inside : m ∈ without l r) : m.1 ≠ l.1 := by
  obtain ⟨before,apart⟩ := List.mem_filter.mp inside
  intro eq
  exact (bne_iff_ne.mp apart) (List.inj_on_of_nodup_map shape.2 before used eq)

private def setLiteral (a : Nat → Bool) (l : Literal Nat) : Nat → Bool :=
  Function.update a l.1 l.2

private theorem keep_false {q : Clause Nat} {a : Nat → Bool} (no : q.eval a = false)
    {l : Literal Nat} (absent : l ∉ q) : q.eval (setLiteral a l) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨m,hm,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  by_cases name : m.1 = l.1
  · have value : l.2 = m.2 := by simpa only [setLiteral,name,Function.update_self] using bit
    exact absent ((Prod.ext name value.symm : m = l) ▸ hm)
  · have old : a m.1 = m.2 := by simpa only [setLiteral,Function.update_of_ne name] using bit
    exact Bool.false_ne_true (no.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨m,hm,old⟩))

private theorem compatible_literals {q : Clause Nat} {a : Nat → Bool} (no : q.eval a = false)
    {l m : Literal Nat} (left : l ∉ q) (right : m ∉ q) (ok : m ≠ opposite l) :
    ∃ b : Nat → Bool, q.eval b = false ∧ b l.1 = l.2 ∧ b m.1 = m.2 := by
  let b := setLiteral (setLiteral a m) l
  refine ⟨b,keep_false (keep_false no right) left,by simp [b,setLiteral],?_⟩
  by_cases name : m.1 = l.1
  · have value : m.2 = l.2 := by
      have different : m.2 ≠ !l.2 := fun bit => ok (Prod.ext name bit)
      cases b₁ : m.2 <;> cases b₂ : l.2 <;> simp_all
    simp [b,setLiteral,name,value]
  · simp [b,setLiteral,name]

private theorem outside_pick {r q : Clause Nat} (shape : r.IsExactThreeDistinct) (short : q.length ≤ 2) :
    ∃ l ∈ r, l ∉ q := by
  by_contra no
  have all : r ⊆ q := fun l present => Classical.byContradiction (fun absent => no ⟨l,present,absent⟩)
  have larger := List.Nodup.length_le_of_subset (shape.2.of_map Prod.fst) all
  have size := shape.1
  omega

theorem pair_entails_short {r s q : Clause Nat}
    (left : r.IsExactThreeDistinct) (right : s.IsExactThreeDistinct) (short : q.length ≤ 2)
    (falsifiable : ∃ a : Nat → Bool, q.eval a = false) :
    (∀ a : Nat → Bool, r.eval a = true → s.eval a = true → q.eval a = true) ↔
      ∃ l ∈ r, opposite l ∈ s ∧ (without l r).Perm q ∧ (without (opposite l) s).Perm q := by
  constructor
  · intro law
    obtain ⟨a,no⟩ := falsifiable
    have clash (l : Literal Nat) (hl : l ∈ r) (ln : l ∉ q)
        (m : Literal Nat) (hm : m ∈ s) (mn : m ∉ q) : m = opposite l := by
      by_contra apart
      obtain ⟨b,bad,yesL,yesR⟩ := compatible_literals no ln mn apart
      have yes := law b ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,yesL⟩)
        ((Clause.eval_eq_true_iff ..).mpr ⟨m,hm,yesR⟩)
      rw [bad] at yes
      contradiction
    obtain ⟨l,hl,ln⟩ := outside_pick left short
    obtain ⟨m,hm,mn⟩ := outside_pick right short
    have link := clash l hl ln m hm mn
    have hr : without l r ⊆ q := by
      intro v hv
      obtain ⟨old,apart⟩ := List.mem_filter.mp hv
      by_contra vn
      have same := opposite_injective ((clash v old vn m hm mn).symm.trans link)
      exact (bne_iff_ne.mp apart) same
    have hs : without m s ⊆ q := by
      intro v hv
      obtain ⟨old,apart⟩ := List.mem_filter.mp hv
      by_contra vn
      exact (bne_iff_ne.mp apart) ((clash l hl ln v old vn).trans link.symm)
    refine ⟨l,hl,link ▸ hm,?_⟩
    have permL := (List.subperm_of_subset ((without_names left l).of_map Prod.fst) hr).perm_of_length_le
      (by rw [without_size left hl]; exact short)
    have permR := (List.subperm_of_subset ((without_names right m).of_map Prod.fst) hs).perm_of_length_le
      (by rw [without_size right hm]; exact short)
    exact ⟨permL,link ▸ permR⟩
  · rintro ⟨l,_,_,permL,permR⟩ a onL onR
    have forms := CanonicalResidual.BoundedInputResolution.join_sound r s l a onL onR
    change ((without l r ++ without (opposite l) s) : Clause Nat).eval a = true at forms
    have equal : (without l r ++ without (opposite l) s).Perm (q ++ q) := permL.append permR
    rw [clause_eval_perm equal] at forms
    obtain ⟨m,used,on⟩ := (Clause.eval_eq_true_iff ..).mp forms
    exact (Clause.eval_eq_true_iff ..).mpr ⟨m,(List.mem_append.mp used).elim id id,on⟩

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs
