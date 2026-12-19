import ResidualWideClauseCount
import BinaryCoreBarrier

/-! Fixing the auxiliary variables of an exact joint boundary leaves a majority-closed relation. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary

open Cslib.Logic.PL BoundaryStates
open CriticalCore (outer)

variable {I : Type}

def Holds (blocks : I → Finset Nat) (sign a : Nat → Bool) : Prop :=
  ∀ i, ∃ v ∈ blocks i, a v = sign v

def RepresentsAll (f : CNF Nat) (aux : Finset Nat) (blocks : I → Finset Nat)
    (sign : Nat → Bool) : Prop :=
  ∀ a, ExtendsBy f aux a ↔ Holds blocks sign a

abbrev Phase (aux : Finset Nat) := ↥aux → Bool

def InPhase (f : CNF Nat) (aux : Finset Nat) (q : Phase aux) (b : Nat → Bool) : Prop :=
  (∀ v (used : v ∈ aux), b v = q ⟨v,used⟩) ∧ f.eval b = true

theorem boundary_disjoint_aux {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {sign : Nat → Bool} (exact : RepresentsAll f aux blocks sign)
    (nonempty : ∀ i, (blocks i).Nonempty)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) (i : I) :
    Disjoint (blocks i) aux := by
  classical
  apply Finset.disjoint_left.mpr
  intro v here hidden
  let a (w : Nat) := if w ∈ blocks i ∧ w ≠ v then !(sign w) else sign w
  let d (w : Nat) := if w ∈ blocks i then !(sign w) else sign w
  have accepted : Holds blocks sign a := by
    intro j
    by_cases same : j = i
    · subst j
      exact ⟨v,here,by simp [a]⟩
    · obtain ⟨w,used⟩ := nonempty j
      have outside : w ∉ blocks i := fun atI => Finset.disjoint_left.mp (apart same) used atI
      exact ⟨w,used,by simp [a,outside]⟩
  obtain ⟨b,agrees,model⟩ := (exact a).mpr accepted
  have extended : ExtendsBy f aux d := by
    refine ⟨b,fun w outside => (agrees w outside).trans ?_,model⟩
    have different : w ≠ v := fun same => outside (same.symm ▸ hidden)
    simp [a,d,different]
  obtain ⟨w,used,yes⟩ := (exact d).mp extended i
  simp [d,used] at yes

def RepresentsRelation (f : CNF Nat) (aux : Finset Nat) (target : (Nat → Bool) → Prop) : Prop :=
  ∀ a, ExtendsBy f aux a ↔ target a

def ExtendsTriples (target : (Nat → Bool) → Prop) : Prop :=
  ∀ pins : Finset Nat, pins.card ≤ 3 → ∀ a : Nat → Bool,
    ∃ b : Nat → Bool, (∀ v ∈ pins, b v = a v) ∧ target b

private theorem row_without_aux_true {f : CNF Nat} {aux : Finset Nat} {target : (Nat → Bool) → Prop}
    (exact : RepresentsRelation f aux target) (free : ExtendsTriples target)
    {r : Clause Nat} (used : r ∈ f) (small : r.length ≤ 3) (outside : ∀ l ∈ r, l.1 ∉ aux)
    (a : Nat → Bool) : Clause.eval a r = true := by
  let names := (r.map Prod.fst).toFinset
  have few : names.card ≤ r.length := by
    simpa only [List.length_map] using List.toFinset_card_le (r.map Prod.fst)
  obtain ⟨b,sameB,accept⟩ := free names (few.trans small) a
  obtain ⟨c,sameC,model⟩ := (exact b).mpr accept
  obtain ⟨l,here,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  have named : l.1 ∈ names := List.mem_toFinset.mpr (List.mem_map_of_mem here)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,here,
    ((sameC _ (outside l here)).trans (sameB _ named)).symm.trans on⟩

theorem phase_majority_of_triples {f : CNF Nat} {aux : Finset Nat} {target : (Nat → Bool) → Prop}
    (exact : RepresentsRelation f aux target) (free : ExtendsTriples target)
    (width : ∀ r ∈ f, r.length ≤ 3) (q : Phase aux) :
    MajorityClosed (InPhase f aux q) := by
  classical
  intro a b c ha hb hc
  let m (v : Nat) := majority (a v) (b v) (c v)
  have fixed (v : Nat) (used : v ∈ aux) : m v = q ⟨v,used⟩ :=
    majorityFirstSecond _ _ _ _ (ha.1 v used) (hb.1 v used)
  refine ⟨fixed,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  by_cases outside : ∀ l ∈ r, l.1 ∉ aux
  · exact row_without_aux_true exact free used (width r used) outside m
  by_cases works : ∃ l ∈ r, ∃ inside : l.1 ∈ aux, q ⟨l.1,inside⟩ = l.2
  · obtain ⟨l,seen,inside,on⟩ := works
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,(fixed _ inside).trans on⟩
  push Not at outside
  obtain ⟨l,seen,inside⟩ := outside
  have shorter : (outer aux r).length < r.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨l,seen,by simp [inside]⟩
  have small : (outer aux r).length ≤ 2 := by have high := width r used; omega
  have onOuter (d : Nat → Bool) (ok : InPhase f aux q d) :
      Clause.eval d (outer aux r) = true := by
    obtain ⟨p,present,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ok.2 r used)
    have external : p.1 ∉ aux := fun internal => works ⟨p,present,internal,(ok.1 _ internal).symm.trans on⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨p,List.mem_filter.mpr ⟨present,decide_eq_true external⟩,on⟩
  have closed := BinaryCoreSummary.widthTwo_majority [outer aux r]
    (by intro s here; simpa using (List.mem_singleton.mp here) ▸ small)
  have result : CNF.eval m [outer aux r] = true := closed a b c
    (by simpa [CNF.eval_cons] using onOuter a ha)
    (by simpa [CNF.eval_cons] using onOuter b hb)
    (by simpa [CNF.eval_cons] using onOuter c hc)
  have publicTrue : Clause.eval m (outer aux r) = true := by simpa [CNF.eval_cons] using result
  obtain ⟨p,present,on⟩ := (Clause.eval_eq_true_iff ..).mp publicTrue
  exact (Clause.eval_eq_true_iff ..).mpr ⟨p,(List.mem_filter.mp present).1,on⟩

theorem phase_majority {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {sign : Nat → Bool} (exact : RepresentsAll f aux blocks sign)
    (large : ∀ i, 4 ≤ (blocks i).card) (width : ∀ r ∈ f, r.length ≤ 3) (q : Phase aux) :
    MajorityClosed (InPhase f aux q) := by
  classical
  apply phase_majority_of_triples exact _ width q
  intro pins cap a
  let b (v : Nat) := if v ∈ pins then a v else sign v
  refine ⟨b,fun v hv => by simp [b,hv],?_⟩
  intro i
  obtain ⟨v,used,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := pins) (t := blocks i) (by have enough := large i; omega)
  exact ⟨v,used,by simp [b,fresh]⟩

end CanonicalResidual.WideAuxiliary.JointBoundary

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.boundary_disjoint_aux
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.phase_majority
