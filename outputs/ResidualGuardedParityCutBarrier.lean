import ResidualGuardedParityCut

/-! A cut with only positive suffix occurrences can retain exponentially many distinct continuations. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier

open Cslib.Logic.PL
open Cofactor (Assignment)
open AffinePropagationBarrier (original)

abbrev Word (n : Nat) := Fin n → Bool

def lo {n : Nat} (i : Fin n) : Nat := 3*i.val
def hi {n : Nat} (i : Fin n) : Nat := 3*i.val+1
def read {n : Nat} (i : Fin n) : Nat := 3*i.val+2

private def pastPair {n : Nat} (i : Fin n) : CNF Nat :=
  [[(lo i,true),(hi i,true)],[(lo i,false),(hi i,false)]]

private def futurePair {n : Nat} (i : Fin n) : CNF Nat :=
  [[(lo i,true),(read i,false)],[(hi i,true),(read i,true)]]

def past (n : Nat) : CNF Nat := (List.finRange n).flatMap pastPair
def future (n : Nat) : CNF Nat := (List.finRange n).flatMap futurePair

private theorem eval_flat {n : Nat} (f : Fin n → CNF Nat) (a : Assignment) :
    CNF.eval a ((List.finRange n).flatMap f) = true ↔ ∀ i, (f i).eval a = true := by
  simp only [CNF.eval_eq_true_iff,List.mem_flatMap]
  constructor
  · intro all i c hc
    exact all c ⟨i,by simp,hc⟩
  · rintro all c ⟨i,_,hc⟩
    exact all i c hc

private theorem eval_past_pair {n : Nat} (i : Fin n) (a : Assignment) :
    (pastPair i).eval a = true ↔ a (hi i) = !(a (lo i)) := by
  cases hl : a (lo i) <;> cases hh : a (hi i) <;>
    simp [pastPair,CNF.eval_cons,Clause.eval_cons,Literal.eval,hl,hh]

private theorem eval_future_pair {n : Nat} (i : Fin n) (a : Assignment) :
    (futurePair i).eval a = true ↔
      (a (read i) = true → a (lo i) = true) ∧ (a (read i) = false → a (hi i) = true) := by
  cases hr : a (read i) <;>
    simp [futurePair,CNF.eval_cons,Clause.eval_cons,Literal.eval,hr]

theorem pair_compression (n : Nat) (a : Assignment) :
    (past n ++ future n).eval a = true ↔
      ∀ i : Fin n, a (lo i) = a (read i) ∧ a (hi i) = !(a (read i)) := by
  rw [CNF.eval_append,Bool.and_eq_true,past,future,eval_flat,eval_flat]
  constructor
  · rintro ⟨left,right⟩ i
    have h := (eval_past_pair i a).mp (left i)
    have g := (eval_future_pair i a).mp (right i)
    cases ha : a (lo i) <;> cases hb : a (hi i) <;> cases hc : a (read i) <;>
      simp_all
  · intro both
    constructor
    · intro i
      apply (eval_past_pair i a).mpr
      rw [(both i).1,(both i).2]
    · intro i
      apply (eval_future_pair i a).mpr
      rw [(both i).1,(both i).2]
      simp

private theorem scope_past {n : Nat} {v : Nat} :
    v ∈ scope (past n) ↔ ∃ i : Fin n, v = lo i ∨ v = hi i := by
  rw [mem_scope]
  constructor
  · rintro ⟨c,h,b,l⟩
    obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp h
    simp only [pastPair,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at l <;>
      exact ⟨i,l.imp And.left And.left⟩
  · rintro ⟨i,rfl | rfl⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_self⟩,true,List.mem_cons_self⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_self⟩,true,by simp⟩

theorem positive_shared (n : Nat) {c : Clause Nat} (hc : c ∈ future n)
    {l : Literal Nat} (hl : l ∈ c) (inside : l.1 ∈ shared (past n) (future n)) : l.2 = true := by
  obtain ⟨i,_,pair⟩ := List.mem_flatMap.mp hc
  have left := scope_past.mp (Finset.mem_inter.mp inside).1
  have ext (j : Fin n) : read i ≠ lo j ∧ read i ≠ hi j := by unfold read lo hi; omega
  simp only [futurePair,List.mem_cons,List.not_mem_nil,or_false] at pair
  rcases pair with rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl | rfl
  · rfl
  · obtain ⟨j,h | h⟩ := left
    · exact ((ext j).1 h).elim
    · exact ((ext j).2 h).elim
  · rfl
  · rfl

private theorem lo_shared {n : Nat} (i : Fin n) : lo i ∈ shared (past n) (future n) := by
  refine Finset.mem_inter.mpr ⟨scope_past.mpr ⟨i,Or.inl rfl⟩,mem_scope.mpr ?_⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_self⟩,true,List.mem_cons_self⟩

private theorem hi_shared {n : Nat} (i : Fin n) : hi i ∈ shared (past n) (future n) := by
  refine Finset.mem_inter.mpr ⟨scope_past.mpr ⟨i,Or.inr rfl⟩,mem_scope.mpr ?_⟩
  refine ⟨[(hi i,true),(read i,true)],List.mem_flatMap.mpr ⟨i,by simp,?_⟩,true,List.mem_cons_self⟩
  simp [futurePair]

theorem cut_width (n : Nat) : (shared (past n) (future n)).card = 2*n := by
  let name (p : Fin n × Bool) := if p.2 then hi p.1 else lo p.1
  have injective : Function.Injective name := by
    rintro ⟨i,b⟩ ⟨j,c⟩ same
    cases b <;> cases c <;> simp [name,lo,hi] at same ⊢ <;>
      try exact Fin.ext (by omega)
    all_goals omega
  have eq : shared (past n) (future n) = Finset.univ.image name := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨i,rfl | rfl⟩ := scope_past.mp (Finset.mem_inter.mp h).1
      · exact ⟨(i,false),rfl⟩
      · exact ⟨(i,true),rfl⟩
    · rintro ⟨⟨i,b⟩,rfl⟩
      cases b
      · exact lo_shared i
      · exact hi_shared i
  rw [eq,Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Nat.mul_comm]

def assignment {n : Nat} (x y : Word n) : Assignment := fun v =>
  if inRange : v/3 < n then
    if v%3=0 then x ⟨v/3,inRange⟩ else if v%3=1 then !(x ⟨v/3,inRange⟩) else y ⟨v/3,inRange⟩
  else false

@[simp] theorem assignment_lo {n : Nat} (x y : Word n) (i : Fin n) : assignment x y (lo i) = x i := by
  have div : lo i / 3 = i.val := by unfold lo; omega
  have rem : lo i % 3 = 0 := by unfold lo; omega
  simp [assignment,div,rem,i.isLt]

@[simp] theorem assignment_hi {n : Nat} (x y : Word n) (i : Fin n) : assignment x y (hi i) = !(x i) := by
  have div : hi i / 3 = i.val := by unfold hi; omega
  have rem : hi i % 3 = 1 := by unfold hi; omega
  simp [assignment,div,rem,i.isLt]

@[simp] theorem assignment_read {n : Nat} (x y : Word n) (i : Fin n) : assignment x y (read i) = y i := by
  have div : read i / 3 = i.val := by unfold read; omega
  have rem : read i % 3 = 2 := by unfold read; omega
  simp [assignment,div,rem,i.isLt]

theorem past_model {n : Nat} (x y : Word n) : (past n).eval (assignment x y) = true := by
  rw [past,eval_flat]
  intro i
  simp [eval_past_pair]

theorem boundary_antichain {n : Nat} (x y z w : Word n)
    (more : Dominates (future n) (shared (past n) (future n)) (assignment x z) (assignment y w)) :
    x = y := by
  funext i
  have low : [(lo i,true),(read i,false)] ∈ future n :=
    List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_self⟩
  have high : [(hi i,true),(read i,true)] ∈ future n :=
    List.mem_flatMap.mpr ⟨i,by simp,by simp [futurePair]⟩
  have lowOK := more _ low (lo i,true) List.mem_cons_self (lo_shared i)
  have highOK := more _ high (hi i,true) List.mem_cons_self (hi_shared i)
  cases hx : x i <;> cases hy : y i <;> simp_all

private theorem legal (n : Nat) : ∀ c ∈ past n ++ future n, 0 < c.length ∧ c.length ≤ 3 := by
  intro c h
  rcases List.mem_append.mp h with left | right
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp left
    simp only [pastPair,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> exact (by decide : 0 < 2 ∧ 2 ≤ 3)
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp right
    simp only [futurePair,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> exact (by decide : 0 < 2 ∧ 2 ≤ 3)

def family (n : Nat) := encode (past n ++ future n)

def Accepts {n : Nat} (x y : Word n) : Prop :=
  ∃ b : Assignment, b ∘ original = assignment x y ∧ AffineUnitPropagation.Holds (family n) b

theorem accepts_exact {n : Nat} (x y : Word n) : Accepts x y ↔ x = y := by
  rw [Accepts,family,projection _ (legal n),pair_compression]
  constructor
  · intro h
    funext i
    simpa only [assignment_lo,assignment_read] using (h i).1
  · rintro rfl i
    simp

theorem summary_lower {n : Nat} {Label : Type} [Finite Label] (label : Word n → Label)
    (test : Label → Word n → Prop) (exactOn : ∀ x y, test (label x) y ↔ Accepts x y) :
    2^n ≤ Nat.card Label := by
  have injective : Function.Injective label := by
    intro x y same
    have h := (exactOn x x).mpr ((accepts_exact x x).mpr rfl)
    rw [same] at h
    exact ((accepts_exact y x).mp ((exactOn y x).mp h)).symm
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using Nat.card_le_card_of_injective label injective

theorem product_cover_lower {n : Nat} {Label : Type} [Finite Label]
    (left right : Label → Word n → Prop)
    (exactOn : ∀ x y, (∃ l, left l x ∧ right l y) ↔ Accepts x y) :
    2^n ≤ Nat.card Label := by
  classical
  have cover (x : Word n) : ∃ l, left l x ∧ right l x := (exactOn x x).mpr ((accepts_exact x x).mpr rfl)
  choose pick used using cover
  have injective : Function.Injective pick := by
    intro x y same
    apply (accepts_exact x y).mp
    exact (exactOn x y).mp ⟨pick x,(used x).1,same ▸ (used y).2⟩
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using Nat.card_le_card_of_injective pick injective

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier.cut_width
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier.positive_shared
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier.boundary_antichain
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier.pair_compression
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier.accepts_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier.summary_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Barrier.product_cover_lower
