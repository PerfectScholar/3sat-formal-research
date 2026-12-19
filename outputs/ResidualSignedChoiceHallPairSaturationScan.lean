import ResidualSignedChoiceHallPairSaturation
import ResidualSignedChoiceHallMandatorySignScan
import ResidualSignedChoiceHallGirth

/-! At saturation, record only invalid signs and overlapping pairs, then use 2-SAT. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation

open Cslib.Logic.PL Cslib.Complexity

def menu (q : SignQuery) (p : Literal Nat) : List Nat :=
  let pair := q.2.2.getD p.1 ([],[])
  if p.2 then pair.2 else pair.1

def options (q : SignQuery) (i : Fin q.2.2.length) (b : Bool) : Finset Nat := (menu q (i.val,b)).toFinset

def goodPin (q : SignQuery) (p : Literal Nat) : Bool :=
  let values := menu q p
  values.dedup.length == 2 && values.all q.2.1.contains

def overlap (q : SignQuery) (p r : Literal Nat) : Bool := (menu q p).any (menu q r).contains

def alphabet (q : SignQuery) : Pins := (List.range q.2.2.length).flatMap (fun i => [(i,false),(i,true)])

def violates (q : SignQuery) (ps : Pins) : Bool :=
  if ps.length == 1 then !goodPin q (ps.headD (0,false)) else
  if ps.length == 2 then overlap q (ps.headD (0,false)) (ps.getD 1 (0,false)) else false

def compile (q : SignQuery) : CNF Nat := ((plans 2 (alphabet q)).filter (violates q)).map denial

def gate (q : SignQuery) : Bool := q.2.1.dedup.length == 2*q.2.2.length &&
  q.2.2.all (fun p => decide (p.1.dedup.length ≤ 2) && decide (p.2.dedup.length ≤ 2))

def solve (q : SignQuery) : Option Bool := if gate q then some (TwoSAT.solve (compile q)) else none

theorem dedup_count (ls : List Nat) : ls.dedup.length = ls.toFinset.card := by
  rw [← List.toFinset_dedup (l := ls),List.toFinset_card_of_nodup (List.nodup_dedup _)]

theorem alphabet_mem {q : SignQuery} {l : Literal Nat} : l ∈ alphabet q ↔ l.1 < q.2.2.length := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [alphabet,List.mem_flatMap,Prod.mk.injEq,eq_comm]

theorem goodPin_exact {q : SignQuery} {p : Literal Nat} : goodPin q p = true ↔
    (menu q p).toFinset.card = 2 ∧ (menu q p).toFinset ⊆ q.2.1.toFinset := by
  simp [goodPin,dedup_count,List.all_eq_true,Finset.subset_iff]

theorem overlap_exact {q : SignQuery} {p r : Literal Nat} : overlap q p r = true ↔
    ¬ Disjoint (menu q p).toFinset (menu q r).toFinset := by
  classical
  simp [overlap,List.any_eq_true,Finset.disjoint_left]

theorem selected_distinct {cap : Nat} {ls ps : Pins} (picked : ps ∈ plans cap ls) : (names ps).Nodup := by
  induction cap generalizing ls ps with
  | zero =>
    have empty : ps = [] := List.mem_singleton.mp picked
    simp [empty,names]
  | succ k ih =>
    rw [plans,List.mem_cons] at picked
    rcases picked with rfl | rest
    · simp [names]
    · obtain ⟨l,_,below⟩ := List.mem_flatMap.mp rest
      obtain ⟨tail,seen,rfl⟩ := List.mem_map.mp below
      apply List.nodup_cons.mpr
      refine ⟨fun same => ?_,ih seen⟩
      obtain ⟨p,used,eq⟩ := List.mem_map.mp same
      have available := (List.mem_filter.mp (plans_scope seen used)).2
      exact (bne_iff_ne.mp available) eq

private theorem bad_denial {q : SignQuery} {ps : Pins} {a : Nat → Bool} (yes : (compile q).eval a = true)
    (listed : ps ∈ plans 2 (alphabet q)) (bad : violates q ps = true) : ¬ ∀ l ∈ ps,a l.1 = l.2 := by
  intro agrees
  have clause : denial ps ∈ compile q := List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,bad⟩)
  have good := (CNF.eval_eq_true_iff ..).mp yes _ clause
  rw [denial_false_iff.mpr agrees] at good
  exact Bool.noConfusion good

theorem compile_exact (q : SignQuery) (a : Nat → Bool) :
    (compile q).eval a = true ↔ PairLayout q.2.1.toFinset (options q) (fun i => a i.val) := by
  classical
  constructor
  · intro pass
    constructor
    · intro i
      let p : Literal Nat := (i.val,a i.val)
      have valid : goodPin q p = true := by
        by_contra invalid
        have listed : [p] ∈ plans 2 (alphabet q) := plans_complete
          (fun l hl => (List.mem_singleton.mp hl).symm ▸ alphabet_mem.mpr i.isLt) (by simp [names]) (Nat.le_succ 1)
        have bad : violates q [p] = true := by simp [violates,Bool.eq_false_iff.mpr invalid]
        exact (bad_denial pass listed bad) (by simp [p])
      exact goodPin_exact.mp valid
    · intro i _ j _ neq
      change Disjoint (options q i (a i.val)) (options q j (a j.val))
      by_contra collide
      let p : Literal Nat := (i.val,a i.val)
      let r : Literal Nat := (j.val,a j.val)
      have both : [p,r] ⊆ alphabet q := by
        intro l used
        simp only [List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl
        · exact alphabet_mem.mpr i.isLt
        · exact alphabet_mem.mpr j.isLt
      have distinct : (names [p,r]).Nodup := by
        have diff : i.val ≠ j.val := fun eq => neq (Fin.ext eq)
        simp [names,p,r,diff]
      have listed := plans_complete both distinct (show [p,r].length ≤ 2 from Nat.le_refl 2)
      have bad : violates q [p,r] = true := by
        have exact : overlap q p r = true := overlap_exact.mpr collide
        simpa [violates] using exact
      exact (bad_denial pass listed bad) (by simp [p,r])
  · intro layout
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row emitted
    obtain ⟨ps,there,rfl⟩ := List.mem_map.mp emitted
    obtain ⟨listed,bad⟩ := List.mem_filter.mp there
    by_contra fails
    have same := denial_false_iff.mp (Bool.eq_false_iff.mpr fails)
    have small := plan_width listed
    have unique := selected_distinct listed
    cases ps with
    | nil => simp [violates] at bad
    | cons p rest =>
      have liveP := alphabet_mem.mp (plans_scope listed (List.mem_cons_self : p ∈ p :: rest))
      let i : Fin q.2.2.length := ⟨p.1,liveP⟩
      have eqP : (i.val,a i.val) = p := Prod.ext rfl (same _ List.mem_cons_self)
      cases rest with
      | nil =>
        have allowed : goodPin q p = true := by
          rw [← eqP]
          exact goodPin_exact.mpr (layout.1 i)
        simp [violates,allowed] at bad
      | cons r last =>
        have liveR := alphabet_mem.mp (plans_scope listed (List.mem_cons_of_mem _ (List.mem_cons_self : r ∈ r :: last)))
        let j : Fin q.2.2.length := ⟨r.1,liveR⟩
        have eqR : (j.val,a j.val) = r := Prod.ext rfl (same _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases last with
        | nil =>
          have neq : i ≠ j := by
            intro eq
            have collision : p.1 = r.1 := congrArg Fin.val eq
            simp [names,collision] at unique
          have disjoint : Disjoint (menu q p).toFinset (menu q r).toFinset := by
            rw [← eqP,←eqR]
            exact layout.2 trivial trivial neq
          have no : overlap q p r ≠ true := fun h => (overlap_exact.mp h) disjoint
          exact no (by simpa [violates] using bad)
        | cons _ _ => simp at small

theorem compile_width (q : SignQuery) : ∀ r ∈ compile q,r.length ≤ 2 := by
  intro r emitted
  obtain ⟨ps,used,rfl⟩ := List.mem_map.mp emitted
  simpa [denial] using plan_width (List.mem_filter.mp used).1

theorem gate_exact (q : SignQuery) : gate q = true ↔
    q.2.1.toFinset.card = 2 * Fintype.card (Fin q.2.2.length) ∧ ∀ i b,(options q i b).card ≤ 2 := by
  simp only [gate,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,dedup_count,Fintype.card_fin]
  apply and_congr_right
  intro _
  constructor
  · intro all i b
    have read : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
    have both := all _ (List.getElem_mem i.isLt)
    cases b
    · simpa [options,menu,read] using both.1
    · simpa [options,menu,read] using both.2
  · intro bound p used
    obtain ⟨j,inJ,rfl⟩ := List.mem_iff_getElem.mp used
    let i : Fin q.2.2.length := ⟨j,inJ⟩
    have read : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
    exact ⟨by simpa [options,menu,read] using bound i false,by simpa [options,menu,read] using bound i true⟩

theorem solve_exact {q : SignQuery} (shape : gate q = true) :
    solve q = some true ↔ Feasible q.2.1.toFinset (options q) := by
  obtain ⟨sized,cap⟩ := (gate_exact q).mp shape
  rw [solve,ite_eq_left shape,Option.some.injEq,TwoSAT.solve_eq_true_iff, and_iff_right (compile_width q),saturation_exact sized cap]
  constructor
  · rintro ⟨a,solved⟩
    exact ⟨fun i => a i.val,(compile_exact q a).mp solved⟩
  · rintro ⟨sign,layout⟩
    let a (v : Nat) := if h : v < q.2.2.length then sign ⟨v,h⟩ else false
    have same : (fun i : Fin q.2.2.length => a i.val) = sign := funext (fun i => by simp [a,i.isLt])
    exact ⟨a,(compile_exact q a).mpr (same.symm ▸ layout)⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation
