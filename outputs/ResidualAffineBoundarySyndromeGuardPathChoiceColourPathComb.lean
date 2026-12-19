import ResidualAffineBoundarySyndromeGuardPathChoiceColourInterfaceSharp

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Comb

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph Edge Proper ShortCycleFree adjacent adjacent_iff adjacent_symm)
open ColourApexFold.SquareParityPadding (Scoped)

set_option maxHeartbeats 1250000

def stem (i : Nat) : Nat := 3*i
def tooth (i : Nat) : Nat := 3*i+1
def cap (i : Nat) : Nat := 3*i+2

def links (n : Nat) : List Edge := (List.range (n-1)).map fun i => (stem i,stem (i+1))
def teeth (n : Nat) : List Edge := (List.range n).map fun i => (stem i,tooth i)

def graph (n : Nat) : Graph :=
  (List.range (3*n),links n ++ teeth n ++ [(stem 0,cap 0),(stem (n-1),cap (n-1))])

theorem edge_type {n u v : Nat} :
    (u,v) ∈ (graph n).2 ↔
      (∃ i,i+1 < n ∧ u = stem i ∧ v = stem (i+1)) ∨
      (∃ i,i < n ∧ u = stem i ∧ v = tooth i) ∨
      (u = stem 0 ∧ v = cap 0) ∨ (u = stem (n-1) ∧ v = cap (n-1)) := by
  have range : ∀ i : Nat,i < n-1 ↔ i+1 < n := by intro i; omega
  simp only [graph,links,teeth,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq,
    List.mem_cons,List.not_mem_nil,or_false,range]
  constructor
  · rintro ((⟨i,hi,hu,hv⟩ | ⟨i,hi,hu,hv⟩) | (⟨hu,hv⟩ | ⟨hu,hv⟩))
    · exact Or.inl ⟨i,hi,hu.symm,hv.symm⟩
    · exact Or.inr (Or.inl ⟨i,hi,hu.symm,hv.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,hv⟩))
  · rintro (⟨i,hi,hu,hv⟩ | ⟨i,hi,hu,hv⟩ | capL | capR)
    · exact Or.inl (Or.inl ⟨i,hi,hu.symm,hv.symm⟩)
    · exact Or.inl (Or.inr ⟨i,hi,hu.symm,hv.symm⟩)
    · exact Or.inr (Or.inl capL)
    · exact Or.inr (Or.inr capR)

theorem graph_scoped {n : Nat} (positive : 0 < n) : Scoped (graph n) := by
  rintro ⟨u,v⟩ h
  change u ∈ List.range (3*n) ∧ v ∈ List.range (3*n)
  simp only [List.mem_range]
  rcases edge_type.mp h with ⟨i,hi,rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [stem,tooth,cap] <;> omega

private theorem up {n u v : Nat} (h : (u,v) ∈ (graph n).2) : u < v := by
  rcases edge_type.mp h with ⟨i,hi,rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [stem,tooth,cap] <;> omega

private theorem smaller_end {n u v : Nat} (down : u < v) (edge : adjacent (graph n) u v = true) :
    (u,v) ∈ (graph n).2 := (adjacent_iff.mp edge).resolve_right (fun h => (Nat.not_lt_of_ge down.le) (up h))

private theorem lower_unique {n a b v : Nat} (ah : a < v) (bh : b < v)
    (ae : adjacent (graph n) a v = true) (be : adjacent (graph n) b v = true) : a = b := by
  rcases edge_type.mp (smaller_end ah ae) with ⟨i,hi,ai,x⟩ | ⟨i,hi,ai,x⟩ | ⟨ai,x⟩ | ⟨ai,x⟩ <;>
    rcases edge_type.mp (smaller_end bh be) with ⟨j,hj,bj,y⟩ | ⟨j,hj,bj,y⟩ | ⟨bj,y⟩ | ⟨bj,y⟩ <;>
    simp only [stem,tooth,cap] at ai bj x y <;> omega

private theorem distinct_of_edge {n u v : Nat} (edge : adjacent (graph n) u v = true) : u ≠ v :=
  (adjacent_iff.mp edge).elim (fun h => (up h).ne) (fun h => (up h).ne.symm)

theorem short_cycle_free (n : Nat) : ShortCycleFree (graph n) := by
  constructor
  · intro e h
    exact (up h).ne
  · intro a b c ab bc ca
    have ba := (adjacent_symm _ _ _).trans ab
    have cb := (adjacent_symm _ _ _).trans bc
    have ac := (adjacent_symm _ _ _).trans ca
    have nab := distinct_of_edge ab
    have nbc := distinct_of_edge bc
    have nca := distinct_of_edge ca
    by_cases topA : b < a ∧ c < a
    · exact nbc (lower_unique topA.1 topA.2 ba ca)
    by_cases topB : a < b ∧ c < b
    · exact nca (lower_unique topB.2 topB.1 cb ab)
    have topC : a < c ∧ b < c := by omega
    exact nab (lower_unique topC.1 topC.2 ac bc)
  · intro a b c d ac bd ab bc cd da
    have ba := (adjacent_symm _ _ _).trans ab
    have cb := (adjacent_symm _ _ _).trans bc
    have dc := (adjacent_symm _ _ _).trans cd
    have ad := (adjacent_symm _ _ _).trans da
    have nab := distinct_of_edge ab
    have nbc := distinct_of_edge bc
    have ncd := distinct_of_edge cd
    have nda := distinct_of_edge da
    by_cases topA : b < a ∧ d < a
    · exact bd (lower_unique topA.1 topA.2 ba da)
    by_cases topB : a < b ∧ c < b
    · exact ac (lower_unique topB.1 topB.2 ab cb)
    by_cases topC : b < c ∧ d < c
    · exact bd (lower_unique topC.1 topC.2 bc dc)
    have topD : a < d ∧ c < d := by omega
    exact ac (lower_unique topD.1 topD.2 ad cd)

theorem proper_iff {n : Nat} (positive : 0 < n) (a : Nat → Color) :
    Proper (graph n) a ↔
      (∀ i,i+1 < n → a (stem i) ≠ a (stem (i+1))) ∧
      (∀ i,i < n → a (stem i) ≠ a (tooth i)) ∧
      a (stem 0) ≠ a (cap 0) ∧ a (stem (n-1)) ≠ a (cap (n-1)) := by
  constructor
  · intro proper
    have directed {u v : Nat} (present : (u,v) ∈ (graph n).2) : a u ≠ a v :=
      proper u (graph_scoped positive _ present).1 v (graph_scoped positive _ present).2 (adjacent_iff.mpr (Or.inl present))
    exact ⟨fun i hi => directed (edge_type.mpr (Or.inl ⟨i,hi,rfl,rfl⟩)),
      fun i hi => directed (edge_type.mpr (Or.inr (Or.inl ⟨i,hi,rfl,rfl⟩))),
      directed (edge_type.mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))),
      directed (edge_type.mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))⟩
  · rintro ⟨stemFit,toothFit,left,right⟩
    have directed {u v : Nat} (present : (u,v) ∈ (graph n).2) : a u ≠ a v := by
      rcases edge_type.mp present with ⟨i,hi,rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact stemFit i hi
      · exact toothFit i hi
      · exact left
      · exact right
    exact fun _ _ _ _ h => (adjacent_iff.mp h).elim directed (fun rev => (directed rev).symm)

theorem stem_adjacent_exact (n i j : Nat) :
    adjacent (graph n) (stem i) (stem j) = true ↔
      (i+1 < n ∧ j = i+1) ∨ (j+1 < n ∧ i = j+1) := by
  have forward (a b : Nat) : (stem a,stem b) ∈ (graph n).2 ↔ a+1 < n ∧ b = a+1 := by
    constructor
    · intro h
      rcases edge_type.mp h with ⟨k,hk,x,y⟩ | ⟨k,hk,x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;>
        simp only [stem,tooth,cap] at x y <;> omega
    · rintro ⟨h,rfl⟩
      exact edge_type.mpr (Or.inl ⟨a,h,rfl,rfl⟩)
  simp only [adjacent_iff,forward]

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Comb
