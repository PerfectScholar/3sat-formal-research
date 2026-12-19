import ResidualKernelRup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup

/-! Two bit sets implement the exact local RUP test on lists of literals. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup

open KernelRup (Lit Row opposite)

structure Mask where
  positive : Nat
  negative : Nat
  deriving DecidableEq

def zero : Mask := ⟨0,0⟩

def singleton (l : Lit) : Mask :=
  if l.2 then ⟨2^l.1,0⟩ else ⟨0,2^l.1⟩

def contains (m : Mask) (l : Lit) : Prop :=
  (if l.2 then m.positive else m.negative).testBit l.1 = true

def union (a b : Mask) : Mask :=
  ⟨a.positive ||| b.positive,a.negative ||| b.negative⟩

def flip (m : Mask) : Mask := ⟨m.negative,m.positive⟩

def subtract (a b : Mask) : Mask :=
  ⟨a.positive ^^^ (a.positive &&& b.positive),a.negative ^^^ (a.negative &&& b.negative)⟩

@[simp] theorem not_contains_zero (l : Lit) : ¬ contains zero l := by
  rcases l with ⟨v,s⟩
  cases s <;> simp [contains,zero]

@[simp] theorem contains_singleton {l p : Lit} : contains (singleton p) l ↔ l = p := by
  rcases l with ⟨v,s⟩
  rcases p with ⟨u,t⟩
  cases s <;> cases t <;> simp [singleton,contains,Nat.testBit_two_pow,eq_comm]

@[simp] theorem contains_union {a b : Mask} {l : Lit} :
    contains (union a b) l ↔ contains a l ∨ contains b l := by
  rcases l with ⟨v,s⟩
  cases s <;> simp [contains,union,Bool.or_eq_true]

@[simp] theorem contains_flip {a : Mask} {l : Lit} :
    contains (flip a) l ↔ contains a (opposite l) := by
  rcases l with ⟨v,s⟩
  cases s <;> rfl

private theorem subtract_bit (p q n : Nat) :
    (p ^^^ (p &&& q)).testBit n = true ↔ p.testBit n = true ∧ ¬ q.testBit n = true := by
  rw [Nat.testBit_xor,Nat.testBit_land]
  cases pp : p.testBit n <;> cases qq : q.testBit n <;> decide

@[simp] theorem contains_subtract {a b : Mask} {l : Lit} :
    contains (subtract a b) l ↔ contains a l ∧ ¬ contains b l := by
  rcases l with ⟨v,s⟩
  cases s <;> exact subtract_bit _ _ _

theorem equal_of_contains {a b : Mask} (same : ∀ l, contains a l ↔ contains b l) : a = b := by
  have pos : a.positive = b.positive := by
    apply Nat.eq_of_testBit_eq
    intro v
    exact Bool.eq_iff_iff.mpr (same (v,true))
  have neg : a.negative = b.negative := by
    apply Nat.eq_of_testBit_eq
    intro v
    exact Bool.eq_iff_iff.mpr (same (v,false))
  cases a
  cases b
  congr

def ofRow : Row → Mask
  | [] => zero
  | l :: r => union (singleton l) (ofRow r)

@[simp] theorem contains_ofRow {l : Lit} {r : Row} : contains (ofRow r) l ↔ l ∈ r := by
  induction r with
  | nil => simp [ofRow]
  | cons p r ih => simp [ofRow,ih]

theorem ofRow_flip (r : Row) : ofRow (r.map opposite) = flip (ofRow r) := by
  apply equal_of_contains
  intro l
  simp only [contains_ofRow,contains_flip]
  have involution (l : Lit) : opposite (opposite l) = l := by cases l; simp [opposite]
  constructor
  · intro used
    obtain ⟨v,seen,rfl⟩ := List.mem_map.mp used
    rwa [involution]
  · intro used
    exact List.mem_map.mpr ⟨opposite l,used,involution l⟩

def surviving (facts row : Mask) : Mask := subtract row (flip facts)

theorem ofRow_remaining (facts row : Row) :
    ofRow (KernelRup.remaining facts row) = surviving (ofRow facts) (ofRow row) := by
  apply equal_of_contains
  intro l
  simp [surviving,KernelRup.remaining]

def isUnit (m : Mask) : Bool :=
  ((m.positive == 2^m.positive.log2) && (m.negative == 0)) ||
  ((m.negative == 2^m.negative.log2) && (m.positive == 0))

theorem isUnit_iff {m : Mask} : isUnit m = true ↔ ∃ l, m = singleton l := by
  constructor
  · intro yes
    simp only [isUnit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
    rcases yes with ⟨p,z⟩ | ⟨n,z⟩
    · refine ⟨(m.positive.log2,true),?_⟩
      cases m
      simp only [singleton,ite_true,Mask.mk.injEq]
      exact ⟨p,z⟩
    · refine ⟨(m.negative.log2,false),?_⟩
      cases m
      simp only [singleton,Bool.false_eq_true,ite_false,Mask.mk.injEq]
      exact ⟨z,n⟩
  · rintro ⟨⟨v,b⟩,rfl⟩
    cases b <;> simp [isUnit,singleton,Nat.log2_two_pow]

private theorem zero_ofRow_iff {r : Row} : ofRow r = zero ↔ r = [] := by
  cases r with
  | nil => simp [ofRow]
  | cons l rest =>
    constructor
    · intro empty
      have member : contains (ofRow (l::rest)) l := contains_ofRow.mpr List.mem_cons_self
      rw [empty] at member
      exact (not_contains_zero _ member).elim
    · intro impossible
      cases impossible

private theorem ofRow_singleton (l : Lit) : ofRow [l] = singleton l := by
  apply equal_of_contains
  simp

private theorem nonunit_multiple {l p : Lit} {r : Row} (distinct : l ≠ p) :
    isUnit (ofRow (l :: p :: r)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨v,one⟩ := isUnit_iff.mp yes
  have only (x : Lit) (seen : x ∈ l :: p :: r) : x = v := by
    have member := contains_ofRow.mpr seen
    rw [one] at member
    exact contains_singleton.mp member
  exact distinct ((only l (by simp)).trans (only p (by simp)).symm)

def propagate (facts : Mask) : List Mask → Bool
  | [] => false
  | row :: rest =>
    let residual := surviving facts row
    if residual = zero then true
    else if isUnit residual then propagate (union residual facts) rest
    else false

def check (target : Mask) (hints : List Mask) : Bool := propagate (flip target) hints

private theorem eraseDups_nodup (row : Row) : row.eraseDups.Nodup := by
  cases row with
  | nil => simp
  | cons l rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,eraseDups_nodup _⟩
    intro found
    exact (by simpa using (List.mem_filter.mp (List.mem_eraseDups.mp found)).2)
termination_by row.length
decreasing_by
  simpa only [List.length_cons] using Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem propagate_eq (facts : Row) (hints : List Row) :
    propagate (ofRow facts) (hints.map ofRow) = KernelRup.propagate facts hints := by
  induction hints generalizing facts with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons,propagate,KernelRup.propagate,←ofRow_remaining]
    cases shape : KernelRup.remaining facts row with
    | nil => simp [ofRow]
    | cons pivot tail =>
      cases tail with
      | nil =>
        have nonempty : ofRow [pivot] ≠ zero := fun h => by cases zero_ofRow_iff.mp h
        have unit : isUnit (ofRow [pivot]) = true := isUnit_iff.mpr ⟨pivot,ofRow_singleton pivot⟩
        rw [ite_eq_right nonempty,ite_eq_left unit,ofRow_singleton]
        exact ih (pivot :: facts)
      | cons next tail =>
        have nonempty : ofRow (pivot :: next :: tail) ≠ zero := fun h => by cases zero_ofRow_iff.mp h
        have nodup : (KernelRup.remaining facts row).Nodup := eraseDups_nodup _
        rw [shape] at nodup
        have different : pivot ≠ next := fun equal =>
          (List.nodup_cons.mp nodup).1 (equal.symm ▸ List.mem_cons_self)
        simp [nonempty,nonunit_multiple different]

theorem check_eq (target : Row) (hints : List Row) :
    check (ofRow target) (hints.map ofRow) = KernelRup.check target hints := by
  unfold check KernelRup.check
  rw [← ofRow_flip]
  exact propagate_eq _ _

def Holds (a : Nat → Bool) (m : Mask) : Prop := ∃ l, contains m l ∧ KernelRup.TrueOn a l

def Fits (a : Nat → Bool) (m : Mask) : Prop := ∀ l, contains m l → KernelRup.TrueOn a l

@[simp] theorem holds_ofRow {a : Nat → Bool} {r : Row} :
    Holds a (ofRow r) ↔ KernelRup.Holds a r := by
  simp [Holds,KernelRup.Holds]

private theorem surviving_holds {a : Nat → Bool} {facts row : Mask}
    (fits : Fits a facts) (model : Holds a row) : Holds a (surviving facts row) := by
  obtain ⟨l,seen,on⟩ := model
  refine ⟨l,contains_subtract.mpr ⟨seen,?_⟩,on⟩
  intro removed
  have off := fits _ (contains_flip.mp removed)
  have clash : l.2 = !l.2 := on.symm.trans off
  exact (by decide : ∀ b : Bool, b ≠ !b) _ clash

theorem propagate_conflict {a : Nat → Bool} {facts : Mask} {hints : List Mask}
    (checked : propagate facts hints = true) (fits : Fits a facts)
    (premises : ∀ r ∈ hints, Holds a r) : False := by
  induction hints generalizing facts with
  | nil => simp [propagate] at checked
  | cons r rest ih =>
    let remaining := surviving facts r
    have still : Holds a remaining := surviving_holds fits (premises r List.mem_cons_self)
    by_cases empty : remaining = zero
    · obtain ⟨l,seen,_⟩ := still
      exact not_contains_zero l (empty ▸ seen)
    · by_cases unit : isUnit remaining = true
      · obtain ⟨p,shape⟩ := isUnit_iff.mp unit
        have onP : KernelRup.TrueOn a p := by
          obtain ⟨l,seen,on⟩ := still
          rw [shape] at seen
          exact contains_singleton.mp seen ▸ on
        have newFacts : Fits a (union remaining facts) := by
          intro l used
          rcases contains_union.mp used with new | old
          · rw [shape] at new
            exact (contains_singleton.mp new).symm ▸ onP
          · exact fits l old
        have next : propagate (union remaining facts) rest = true := by
          change (if remaining = zero then true else
            if isUnit remaining then propagate (union remaining facts) rest else false) = true at checked
          simpa [empty,unit] using checked
        exact ih next newFacts (fun row used => premises row (List.mem_cons_of_mem _ used))
      · change (if remaining = zero then true else
          if isUnit remaining then propagate (union remaining facts) rest else false) = true at checked
        simp [empty,unit] at checked

theorem sound {a : Nat → Bool} {target : Mask} {hints : List Mask}
    (checked : check target hints = true) (premises : ∀ r ∈ hints, Holds a r) : Holds a target := by
  classical
  by_contra denied
  have init : Fits a (flip target) := by
    intro l used
    have oppositeSeen := contains_flip.mp used
    have forced : a l.1 ≠ !l.2 := fun contradicts => denied ⟨opposite l,oppositeSeen,contradicts⟩
    have same : a l.1 = !(!l.2) := Bool.eq_not_of_ne forced
    simpa [KernelRup.TrueOn] using same
  exact propagate_conflict checked init premises

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup.check_eq
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup.sound
