import ResidualSharedXORBinaryPairFeedbackSchedule
import ResidualSharedXORBinaryFeedbackBarrier
import ResidualHornPairLinearFixtures

/-! Two different ternary supports cannot learn an informative short clause from an empty frame. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth DistinctSupports
open BinaryCover (Wide)
open PrivateXORProjection (Loads)
open ConsequenceClosure (mem_shortWords)

private theorem short_support (r : Clause Nat) (small : r.length ≤ 2) : (support r).card ≤ 2 := by
  unfold support
  exact (List.toFinset_card_le _).trans (by simpa using small)

private theorem one_free {row denied : Finset Nat} (size : row.card = 3) (degree : denied.card ≤ 2) :
    ∃ x ∈ row, x ∉ denied := by
  by_contra! covered
  have h := Finset.card_le_card (show row ⊆ denied from covered)
  omega

private theorem two_free {left right denied : Finset Nat} (ls : left.card = 3) (rs : right.card = 3)
    (degree : denied.card ≤ 2) (apart : left ≠ right) :
    ∃ x ∈ left, ∃ y ∈ right, x ∉ denied ∧ y ∉ denied ∧ x ≠ y := by
  by_contra no
  obtain ⟨x,hx,nx⟩ := one_free ls degree
  obtain ⟨y,hy,ny⟩ := one_free rs degree
  have same : x = y := by
    by_contra different
    exact no ⟨x,hx,y,hy,nx,ny,different⟩
  have bound : (insert x denied).card ≤ 3 := (Finset.card_insert_le ..).trans (by omega)
  have lSub : left ⊆ insert x denied := by
    intro m used
    by_cases member : m ∈ denied
    · exact Finset.mem_insert_of_mem member
    · have eq : m = x := by
        by_contra diff
        exact no ⟨m,used,y,hy,member,ny,fun eq => diff (eq.trans same.symm)⟩
      exact Finset.mem_insert.mpr (.inl eq)
  have rSub : right ⊆ insert x denied := by
    intro m used
    by_cases member : m ∈ denied
    · exact Finset.mem_insert_of_mem member
    · have eq : m = x := by
        by_contra diff
        exact no ⟨x,hx,m,used,nx,member,Ne.symm diff⟩
      exact Finset.mem_insert.mpr (.inl eq)
  have a := Finset.eq_of_subset_of_card_le lSub (by omega)
  have b := Finset.eq_of_subset_of_card_le rSub (by omega)
  exact apart (a.trans b.symm)

private theorem update_outside (a : Nat → Bool) (c : Clause Nat) (v : Nat) (bit : Bool)
    (off : v ∉ support c) : c.eval (Function.update a v bit) = c.eval a := by
  have agrees : CNF.eval (Function.update a v bit) [c] = CNF.eval a [c] := by
    apply CNF.eval_congr
    intro w used
    obtain ⟨q,hq,sg,hl⟩ := CNF.mem_vars.mp used
    obtain rfl := List.mem_singleton.mp hq
    have apart : w ≠ v := fun eq => off (support_mem.mpr ⟨(w,sg),hl,eq⟩)
    exact Function.update_of_ne apart _ _
  simpa only [CNF.eval_cons,CNF.eval_nil,Bool.and_true] using agrees

theorem short_of_single_trivial {source r : Clause Nat} (size : (support source).card = 3)
    (short : r.length ≤ 2) (derived : ∀ a, source.eval a = true → r.eval a = true)
    (a : Nat → Bool) : r.eval a = true := by
  obtain ⟨v,used,off⟩ := one_free size (short_support r short)
  obtain ⟨l,hl,name⟩ := support_mem.mp used
  have lf : source.eval (Function.update a l.1 l.2) = true := (Clause.eval_eq_true_iff ..).mpr
    ⟨l,hl,Function.update_self ..⟩
  exact (update_outside a r l.1 l.2 (name ▸ off)).symm ▸ derived _ lf

theorem short_of_separated_pair_trivial {left right r : Clause Nat}
    (ls : (support left).card = 3) (rs : (support right).card = 3)
    (apart : support left ≠ support right)
    (short : r.length ≤ 2) (derived : ∀ a, left.eval a = true → right.eval a = true → r.eval a = true)
    (a : Nat → Bool) : r.eval a = true := by
  obtain ⟨v,hv,w,hw,nv,nw,different⟩ := two_free ls rs (short_support r short) apart
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
  obtain ⟨k,hk,rfl⟩ := support_mem.mp hw
  let b := Function.update a l.1 l.2
  let c := Function.update b k.1 k.2
  have hL : left.eval c = true := (Clause.eval_eq_true_iff ..).mpr
    ⟨l,hl,by exact (Function.update_of_ne different _ _).trans (Function.update_self ..)⟩
  have hR : right.eval c = true := (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,Function.update_self ..⟩
  have unchanged : r.eval c = r.eval a := (update_outside b r k.1 k.2 nw).trans (update_outside a r l.1 l.2 nv)
  exact unchanged.symm ▸ derived c hL hR

def factorClause (r : Clause Nat) : Loads :=
  singletons (r.getD 0 (0,false)) (r.getD 1 (0,false)) (r.getD 2 (0,false))

theorem factorClause_exact {r : Clause Nat} (width : r.length = 3) (a : Nat → Bool) :
    PrivateXORProjection.factor (factorClause r) a = true ↔ r.eval a = true := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
    <;> simp_all [factorClause,singletons,PrivateXORProjection.factor,Clause.eval_cons,Bool.or_assoc]

def factorize (f : CNF Nat) : State := (([],[]),f.map factorClause)

theorem factorize_exact {f : CNF Nat} (exactWidth : ∀ r ∈ f, r.length = 3) (a : Nat → Bool) :
    Holds (factorize f) a ↔ f.eval a = true := by
  simp only [factorize,Holds,AffineUnitPropagation.Holds,AffineSystem.Holds,List.not_mem_nil,false_implies,
    implies_true, and_self, true_and, CNF.eval_nil,List.forall_mem_map,CNF.eval_eq_true_iff]
  constructor
  · intro holds r hr
    exact (factorClause_exact (exactWidth r hr) a).mp (holds r hr)
  · intro formula r hr
    exact (factorClause_exact (exactWidth r hr) a).mpr (formula r hr)

theorem distinct_supports_fixed {f : CNF Nat} (shape : DistinctThree f) :
    learned (factorize f) = seed (factorize f) := by
  let s := factorize f
  have wide : Wide s.1.2 := fun _ h => (List.not_mem_nil h).elim
  have cert := seed_valid wide
  have stopped : pick s (seed s) = none := by
    apply List.find?_eq_none.mpr
    intro r listed fired
    obtain ⟨new,lf,hlf,rf,hrf,proved⟩ := (eligible_exact wide cert listed).mp fired
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hlf
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hrf
    have coverSeed (a : Nat → Bool) : (frame s (seed s)).eval a = true := by
      apply frame_eval.mpr
      refine ⟨rfl,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro c hc
      exact ((summary_mem wide).mp hc).2 a rfl
    have entails (a : Nat → Bool) (left : l.eval a = true) (right : q.eval a = true) : r.eval a = true :=
      proved a (coverSeed a) ((factorClause_exact (shape.1 _ hl).1 a).mpr left)
        ((factorClause_exact (shape.1 _ hq).1 a).mpr right)
    have trivial (a : Nat → Bool) : r.eval a = true := by
      by_cases same : l = q
      · subst q
        exact short_of_single_trivial (shape.1 _ hl).2 (catalog_width listed) (fun a h => entails a h h) a
      · have apart : support l ≠ support q := fun eq => same (shape.2 _ hl _ hq eq)
        exact short_of_separated_pair_trivial (shape.1 _ hl).2 (shape.1 _ hq).2 apart
          (catalog_width listed) entails a
    exact new ((summary_mem wide).mpr ⟨listed,fun a _ => trivial a⟩)
  have fixed : next s (seed s) = seed s := by simp only [next,step,stopped]
  exact Function.iterate_fixed fixed _

theorem linear_fixed {f : CNF Nat} (shape : HornPair.LinearThree f) :
    learned (factorize f) = seed (factorize f) := by
  apply distinct_supports_fixed
  refine ⟨shape.1,fun r hr q hq same => ?_⟩
  by_contra diff
  have limit := shape.2 _ hr _ hq diff
  rw [same,Finset.inter_self,(shape.1 q hq).2] at limit
  omega

theorem linear_counterexample_unchanged :
    learned (factorize HornPair.exampleUnsat) = seed (factorize HornPair.exampleUnsat) ∧
    ¬ Satisfiable (factorize HornPair.exampleUnsat) := by
  refine ⟨linear_fixed HornPair.example_linear,?_⟩
  rintro ⟨a,model⟩
  exact HornPair.example_unsat ⟨a,(factorize_exact (fun r hr => (HornPair.example_linear.1 r hr).1) a).mp model⟩

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs
