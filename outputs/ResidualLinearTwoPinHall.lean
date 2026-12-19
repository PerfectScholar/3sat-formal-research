import ResidualLinearPivotUnitBinaryControls
import Mathlib.Combinatorics.Hall.Basic

/-! Localize a conflict by maximizing unsigned Hall deficit before counting
the pairs consumed by the residual rows. -/
namespace CanonicalResidual.LinearTwoPinMinimum

open Cslib.Logic.PL Finset DistinctSupports
open scoped BigOperators

abbrev Rows := Finset (Clause Nat)

def Holds (a : Nat → Bool) (s : Rows) : Prop := ∀ r ∈ s, r.eval a = true

def Sat (s : Rows) : Prop := ∃ a, Holds a s

def Linear (s : Rows) : Prop :=
  ∀ r ∈ s, ∀ t ∈ s, r ≠ t → ((support r) ∩ (support t)).card ≤ 1

def alphabet (s : Rows) : Finset Nat := s.biUnion support

def deficit (s : Rows) : Int := (s.card : Int) - (alphabet s).card

theorem sat_toFinset (f : CNF Nat) : Sat f.toFinset ↔ f.Satisfiable := by
  simp only [Sat,Holds,List.mem_toFinset,CNF.Satisfiable,CNF.eval_eq_true_iff]

theorem assign_distinct {s : Rows} (chosen : s → Nat) (unique : Function.Injective chosen)
    (available : ∀ r : s, chosen r ∈ support r.1) (old : Nat → Bool) :
    ∃ a, Holds a s ∧ ∀ v, v ∉ Set.range chosen → a v = old v := by
  classical
  have witness (r : s) : ∃ l ∈ r.1, l.1 = chosen r := support_mem.mp (available r)
  choose lit listed same using witness
  let a (v : Nat) : Bool := if h : v ∈ Set.range chosen then (lit h.choose).2 else old v
  refine ⟨a,?_ ,fun v absent => by simp only [a,dite_eq_right absent]⟩
  intro r hr
  let i : s := ⟨r,hr⟩
  have present : chosen i ∈ Set.range chosen := ⟨i,rfl⟩
  have index : present.choose = i := unique present.choose_spec
  refine (Clause.eval_eq_true_iff ..).mpr ⟨lit i,listed i,?_⟩
  rw [same i]
  simp only [a,dite_eq_left present,index]

theorem hall_satisfiable {s : Rows} (hall : ∀ t : Finset s, t.card ≤ (t.biUnion fun r => support r.1).card) : Sat s := by
  obtain ⟨pick,unique,available⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun r : s => support r.1)).mp hall
  obtain ⟨a,h,_⟩ := assign_distinct pick unique available (fun _ => false)
  exact ⟨a,h⟩

private theorem has_deficit {f : Rows} (unsat : ¬ Sat f) : ∃ s ⊆ f, 0 < deficit s := by
  have no : ¬ ∀ t : Finset f, t.card ≤ (t.biUnion fun r => support r.1).card := fun h => unsat (hall_satisfiable h)
  push Not at no
  obtain ⟨t,bad⟩ := no
  let s := t.image Subtype.val
  have within : s ⊆ f := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact i.property
  have size : s.card = t.card := Finset.card_image_of_injective _ Subtype.val_injective
  have same : alphabet s = t.biUnion (fun r => support r.1) := by
    ext v
    constructor
    · intro used
      obtain ⟨r,hr,hv⟩ := Finset.mem_biUnion.mp used
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_biUnion.mpr ⟨i,hi,hv⟩
    · intro used
      obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp used
      exact Finset.mem_biUnion.mpr ⟨i.1,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hv⟩
  refine ⟨s,within,?_⟩
  unfold deficit
  rw [size,same]
  omega

theorem maximum_deficit_conflict {f : Rows} (unsat : ¬ Sat f) :
    ∃ s ⊆ f, ¬ Sat s ∧ (alphabet s).card < s.card := by
  classical
  obtain ⟨s,found,maximal⟩ := Finset.exists_max_image f.powerset deficit
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have within := Finset.mem_powerset.mp found
  obtain ⟨w,hw,positive⟩ := has_deficit unsat
  have maxPositive := maximal w (Finset.mem_powerset.mpr hw)
  have fewer : (alphabet s).card < s.card := by unfold deficit at positive maxPositive; omega
  refine ⟨s,within,?_ ,fewer⟩
  rintro ⟨old,model⟩
  let rest := f \ s
  have hall (t : Finset rest) : t.card ≤ (t.biUnion fun r => support r.1 \ alphabet s).card := by
    let extra := t.image Subtype.val
    let names := t.biUnion fun r => support r.1 \ alphabet s
    have extWithin : extra ⊆ rest := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact i.property
    have disj : Disjoint s extra := Finset.disjoint_left.mpr fun r hs ht => (Finset.mem_sdiff.mp (extWithin ht)).2 hs
    have disjNames : Disjoint (alphabet s) names := by
      apply Finset.disjoint_left.mpr
      intro v inS inT
      obtain ⟨i,_,outside⟩ := Finset.mem_biUnion.mp inT
      exact (Finset.mem_sdiff.mp outside).2 inS
    have combined : s ∪ extra ⊆ f := Finset.union_subset within (fun _ hr => (Finset.mem_sdiff.mp (extWithin hr)).1)
    have imageSize : extra.card = t.card := Finset.card_image_of_injective _ Subtype.val_injective
    have unionNames : alphabet (s ∪ extra) = alphabet s ∪ names := by
      simp only [alphabet,Finset.union_biUnion]
      ext v
      simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_sdiff,extra,names,Finset.mem_image]
      constructor
      · rintro (live | ⟨r,⟨i,inT,rfl⟩,inRow⟩)
        · exact .inl live
        · by_cases already : ∃ u ∈ s,v ∈ support u
          · exact .inl already
          · exact .inr ⟨i,inT,inRow,fun included => already (Finset.mem_biUnion.mp included)⟩
      · rintro (live | ⟨i,inT,inRow,_⟩)
        · exact .inl live
        · exact .inr ⟨i.1,⟨i,inT,rfl⟩,inRow⟩
    have bound := maximal (s ∪ extra) (Finset.mem_powerset.mpr combined)
    unfold deficit at bound
    rw [unionNames,Finset.card_union_of_disjoint disj,Finset.card_union_of_disjoint disjNames,imageSize] at bound
    change t.card ≤ names.card
    omega
  obtain ⟨pick,unique,offered⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun r : rest => support r.1 \ alphabet s)).mp hall
  obtain ⟨a,works,agrees⟩ := assign_distinct pick unique (fun r => (Finset.mem_sdiff.mp (offered r)).1) old
  apply unsat
  refine ⟨a,fun r used => ?_⟩
  by_cases localRow : r ∈ s
  · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (model r localRow)
    have inside : l.1 ∈ alphabet s := Finset.mem_biUnion.mpr ⟨r,localRow,support_mem.mpr ⟨l,hl,rfl⟩⟩
    have unchanged : l.1 ∉ Set.range pick := by
      rintro ⟨i,eq⟩
      exact (Finset.mem_sdiff.mp (offered i)).2 (eq.symm ▸ inside)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees _ unchanged).trans yes⟩
  · exact works r (Finset.mem_sdiff.mpr ⟨used,localRow⟩)

def triples (s : Rows) : Rows := s.filter fun r => (support r).card = 3

private def pairs (r : Clause Nat) := (support r).powersetCard 2

theorem pair_charge {s : Rows} (linear : Linear s) (sizes : ∀ r ∈ s, 2 ≤ (support r).card ∧ (support r).card ≤ 3) :
    s.card + 2 * (triples s).card ≤ (alphabet s).card.choose 2 := by
  classical
  have separated : (s : Set (Clause Nat)).PairwiseDisjoint pairs := by
    intro r hr t ht different
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨fromR,two⟩ := Finset.mem_powersetCard.mp hp
    have fromT := (Finset.mem_powersetCard.mp hq).1
    have below : p ⊆ support r ∩ support t := fun v hv => Finset.mem_inter.mpr ⟨fromR hv,fromT hv⟩
    have large := Finset.card_le_card below
    have small := linear r hr t ht different
    omega
  have sub : s.biUnion pairs ⊆ (alphabet s).powersetCard 2 := by
    intro p hp
    obtain ⟨r,hr,used⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨within,two⟩ := Finset.mem_powersetCard.mp used
    exact Finset.mem_powersetCard.mpr ⟨fun _ hv => Finset.mem_biUnion.mpr ⟨r,hr,within hv⟩,two⟩
  have price : ∀ r ∈ s, (pairs r).card = 1 + if (support r).card = 3 then 2 else 0 := by
    intro r hr
    obtain ⟨small,large⟩ := sizes r hr
    rw [pairs,Finset.card_powersetCard]
    interval_cases (support r).card <;> decide
  have cost := Finset.card_le_card sub
  rw [Finset.card_powersetCard,Finset.card_biUnion separated,Finset.sum_congr rfl price,Finset.sum_add_distrib,
    ← Finset.sum_filter] at cost
  simpa [triples,Nat.mul_comm] using cost

theorem scarce_conflict {s : Rows} (linear : Linear s)
    (sizes : ∀ r ∈ s, 2 ≤ (support r).card ∧ (support r).card ≤ 3)
    (few : s.card ≤ 5) (bad : ¬ Sat s) :
    ∃ t ⊆ s, ¬ Sat t ∧ t.card = 5 ∧ (alphabet t).card = 4 ∧ (triples t).card = 0 := by
  obtain ⟨t,within,unsat,fewer⟩ := maximum_deficit_conflict bad
  have count : t.card ≤ 5 := (Finset.card_le_card within).trans few
  have charged := pair_charge (fun r hr u hu => linear r (within hr) u (within hu)) (fun r hr => sizes r (within hr))
  have names : (alphabet t).card ≤ 4 := by omega
  have n4 : (alphabet t).card = 4 := by
    by_contra off
    have nlt : (alphabet t).card ≤ 3 := by omega
    have table : ∀ n ≤ 3, n.choose 2 ≤ n := by
      intro n upper
      interval_cases n <;> decide
    have bound := table _ nlt
    omega
  have cost : t.card + 2 * (triples t).card ≤ 6 := by
    rw [n4] at charged
    exact charged
  exact ⟨t,within,unsat,by omega,n4,by omega⟩

end CanonicalResidual.LinearTwoPinMinimum
