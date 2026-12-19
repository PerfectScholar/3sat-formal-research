import ResidualBinarySaturationIncrementalQuery
import DistinctSupports

/-! Binary rows with at most one neighbouring row have implication paths
of length at most two. A set of names reading each such component at
most once can take arbitrary prescribed bits. -/
namespace CanonicalResidual.LocalBinary.TriangleFreeBarrier

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)
open LocalBinary.Incremental (pins_extend_iff flip_flip)

abbrev Lit := Literal Nat
abbrev Reach (f : CNF Nat) (x y : Lit) := Relation.ReflTransGen f.Implies x y

set_option maxHeartbeats 1300000

structure Layout (b : CNF Nat) : Prop where
  binary : ∀ r ∈ b,r.length = 2 ∧ (support r).card = 2
  linear : ∀ r ∈ b,∀ s ∈ b,r ≠ s → (support r ∩ support s).card ≤ 1
  oneNeighbour : ∀ r ∈ b,∀ s ∈ b,∀ t ∈ b,r ≠ s → r ≠ t →
    (support r ∩ support s).Nonempty → (support r ∩ support t).Nonempty → s = t

structure ReadsOnce (b : CNF Nat) (names : Finset Nat) : Prop where
  single : ∀ r ∈ b,(support r ∩ names).card ≤ 1
  pair : ∀ r ∈ b,∀ s ∈ b,r ≠ s → (support r ∩ support s).Nonempty →
    ((support r ∪ support s) ∩ names).card ≤ 1

private structure Hop (b : CNF Nat) (x y : Lit) (r : Clause Nat) : Prop where
  used : r ∈ b
  left : x.negate ∈ r
  right : y ∈ r
  only : ∀ l ∈ r,l = x.negate ∨ l = y

private theorem Hop.ofArc {b : CNF Nat} {x y : Lit} (edge : b.Implies x y) : ∃ r, Hop b x y r := by
  obtain ⟨r,hr,hx,hy,all⟩ := edge
  exact ⟨r,⟨hr,hx,hy,all⟩⟩

private theorem Hop.names {b : CNF Nat} {x y : Lit} {r : Clause Nat} (h : Hop b x y r) :
    x.1 ∈ support r ∧ y.1 ∈ support r :=
  ⟨support_mem.mpr ⟨x.negate,h.left,rfl⟩,support_mem.mpr ⟨y,h.right,rfl⟩⟩

private theorem Hop.apart {b : CNF Nat} (shape : Layout b) {x y : Lit} {r : Clause Nat} (h : Hop b x y r) :
    x.1 ≠ y.1 := by
  intro same
  have small : support r ⊆ {y.1} := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hz
    rcases h.only l hl with rfl | rfl
    · exact Finset.mem_singleton.mpr same
    · exact Finset.mem_singleton_self _
  have count := Finset.card_le_card small
  rw [(shape.binary r h.used).2,Finset.card_singleton] at count
  omega

private theorem negate_ne (l : Lit) : l.negate ≠ l := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [Std.Sat.Literal.negate]

private theorem consecutive_distinct {b : CNF Nat} (shape : Layout b) {x y z : Lit}
    {r s : Clause Nat} (first : Hop b x y r) (second : Hop b y z s) : r ≠ s := by
  intro eq
  subst s
  rcases first.only y.negate second.left with back | same
  · exact first.apart shape (congrArg (fun l : Lit => l.1) back).symm
  · exact negate_ne y same

private theorem consecutive_meet {b : CNF Nat} {x y z : Lit}
    {r s : Clause Nat} (first : Hop b x y r) (second : Hop b y z s) : (support r ∩ support s).Nonempty :=
  ⟨y.1,Finset.mem_inter.mpr ⟨first.names.2,second.names.1⟩⟩

private theorem two_hops_apart {b : CNF Nat} (shape : Layout b) {x y z : Lit}
    {r s : Clause Nat} (first : Hop b x y r) (second : Hop b y z s) : x.1 ≠ z.1 := by
  intro eq
  have small : ∀ {i j : Nat}, i ∈ support r ∩ support s → j ∈ support r ∩ support s → i = j :=
    Finset.card_le_one_iff.mp (shape.linear r first.used s second.used (consecutive_distinct shape first second))
  have left := Finset.mem_inter.mpr ⟨first.names.1,eq.symm ▸ second.names.2⟩
  have mid := Finset.mem_inter.mpr ⟨first.names.2,second.names.1⟩
  exact first.apart shape (small left mid)

private theorem three_hops_impossible {b : CNF Nat} (shape : Layout b) {x y z w : Lit}
    {r s t : Clause Nat} (first : Hop b x y r) (second : Hop b y z s) (third : Hop b z w t) : False := by
  have rt := shape.oneNeighbour s second.used r first.used t third.used
    (consecutive_distinct shape first second).symm (consecutive_distinct shape second third)
    (by simpa only [Finset.inter_comm] using consecutive_meet first second) (consecutive_meet second third)
  subst t
  have small : ∀ {i j : Nat}, i ∈ support r ∩ support s → j ∈ support r ∩ support s → i = j :=
    Finset.card_le_one_iff.mp (shape.linear r first.used s second.used (consecutive_distinct shape first second))
  have mid := Finset.mem_inter.mpr ⟨first.names.2,second.names.1⟩
  have last := Finset.mem_inter.mpr ⟨third.names.1,second.names.2⟩
  exact second.apart shape (small mid last)

private theorem describe_reach {b : CNF Nat} (shape : Layout b) {x y : Lit} (h : Reach b x y) :
    x = y ∨ (∃ r, Hop b x y r) ∨ ∃ z r s, Hop b x z r ∧ Hop b z y s := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u v p edge ih =>
    obtain ⟨s,last⟩ := Hop.ofArc edge
    rcases ih with rfl | ⟨r,first⟩ | ⟨w,r,t,first,second⟩
    · exact Or.inr (Or.inl ⟨s,last⟩)
    · exact Or.inr (Or.inr ⟨u,r,s,first,last⟩)
    · exact False.elim (three_hops_impossible shape first second last)

theorem reach_same_name {b : CNF Nat} (shape : Layout b) {x y : Lit} (same : x.1 = y.1) :
    Reach b x y ↔ x = y := by
  constructor
  · intro h
    rcases describe_reach shape h with eq | ⟨_,first⟩ | ⟨_,_,_,first,second⟩
    · exact eq
    · exact (first.apart shape same).elim
    · exact (two_hops_apart shape first second same).elim
  · rintro rfl
    exact .refl

theorem layout_satisfiable {b : CNF Nat} (shape : Layout b) : b.Satisfiable := by
  by_contra dead
  have width : LocalBinary.Binary b := fun r hr => (shape.binary r hr).1.le
  rcases (CNF.not_satisfiable_iff_of_width_le_two width).mp dead with empty | ⟨v,one,_⟩
  · simpa using (shape.binary [] empty).1
  · have bad : (v,true) = ((v,false) : Lit) :=
      (reach_same_name shape (x := (v,true)) (y := (v,false)) rfl).mp one
    cases bad

private theorem read_reach {b : CNF Nat} (shape : Layout b) {names : Finset Nat}
    (reads : ReadsOnce b names) {x y : Lit} (hx : x.1 ∈ names) (hy : y.1 ∈ names)
    (reach : Reach b x y) : x = y := by
  rcases describe_reach shape reach with eq | ⟨r,first⟩ | ⟨z,r,s,first,second⟩
  · exact eq
  · have few : ∀ {i j : Nat}, i ∈ support r ∩ names → j ∈ support r ∩ names → i = j :=
      Finset.card_le_one_iff.mp (reads.single r first.used)
    exact (first.apart shape (few (Finset.mem_inter.mpr ⟨first.names.1,hx⟩)
      (Finset.mem_inter.mpr ⟨first.names.2,hy⟩))).elim
  · have few : ∀ {i j : Nat}, i ∈ (support r ∪ support s) ∩ names →
        j ∈ (support r ∪ support s) ∩ names → i = j :=
      Finset.card_le_one_iff.mp (reads.pair r first.used s second.used
        (consecutive_distinct shape first second) (consecutive_meet first second))
    exact (two_hops_apart shape first second (few
      (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ first.names.1,hx⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ second.names.2,hy⟩))).elim

theorem layout_extends {b : CNF Nat} (shape : Layout b) {names : Finset Nat}
    (reads : ReadsOnce b names) (pins : Clause Nat) (inside : ∀ l ∈ pins,l.1 ∈ names)
    (unique : (pins.map Prod.fst).Nodup) :
    ∃ a : Nat → Bool, b.eval a = true ∧ ∀ l ∈ pins,a l.1 = l.2 := by
  have width : LocalBinary.Binary b := fun r hr => (shape.binary r hr).1.le
  apply (pins_extend_iff width pins).mpr
  refine ⟨layout_satisfiable shape,fun l hl r hr reach => ?_⟩
  have against : l = r.negate := read_reach shape reads (inside l hl) (inside r hr) reach
  let a := CNF.applyAssignList pins (fun _ => false)
  have hl' : a l.1 = l.2 := CNF.applyAssignList_eq_of_nodup unique _ hl
  have hr' : a r.1 = r.2 := CNF.applyAssignList_eq_of_nodup unique _ hr
  have flipped : a r.negate.1 = r.negate.2 := by
    rw [← against]
    exact hl'
  exact ((holds_negate a r).mp flipped) hr'

#print axioms reach_same_name
#print axioms layout_extends

end CanonicalResidual.LocalBinary.TriangleFreeBarrier
