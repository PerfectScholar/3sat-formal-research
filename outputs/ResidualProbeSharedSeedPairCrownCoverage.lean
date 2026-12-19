import ResidualProbeSharedSeedPairCrownNative

/-! Equal side sizes can conceal a matching deficit. A dense residual can still admit a crown. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Pivot (drop neighbors)
open Grouped (Groups)
open Function

def fourSide : List Nat := [4,5,6,7]

def balanced : Groups :=
  [[0,5],[0,6],[0,7],[1,4],[1,6],[1,7],[2,4],[2,5],[2,7],
    [3,4],[3,5],[3,6],[3,7],[0,1]]

def deficient : Groups := [[0,4],[1,4],[2,4],[3,5],[3,6],[3,7]]

private theorem disjoint_charge (matchEdges : Edges)
    (apart : matchEdges.Pairwise fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)
    (s : Finset Nat) (covers : edgeCover matchEdges s) : matchEdges.length ≤ s.card := by
  induction matchEdges generalizing s with
  | nil => simp
  | cons first tail ih =>
    obtain ⟨headOK,tailOK⟩ := List.pairwise_cons.mp apart
    have pay (x : Nat) (isEndpoint : x = first.1 ∨ x = first.2) (used : x ∈ s) :
        (first :: tail).length ≤ s.card := by
      have other : edgeCover tail (s.erase x) := by
        intro e he
        obtain ⟨a,b,c,d⟩ := headOK e he
        have notFirst : e.1 ≠ x := isEndpoint.elim (fun eq => eq.symm ▸ a.symm) (fun eq => eq.symm ▸ c.symm)
        have notSecond : e.2 ≠ x := isEndpoint.elim (fun eq => eq.symm ▸ b.symm) (fun eq => eq.symm ▸ d.symm)
        exact (covers e (List.mem_cons_of_mem _ he)).imp
          (fun h => Finset.mem_erase.mpr ⟨notFirst,h⟩) (fun h => Finset.mem_erase.mpr ⟨notSecond,h⟩)
      have bound := ih tailOK _ other
      have size := Finset.card_erase_add_one used
      simp only [List.length_cons]
      omega
    exact (covers first List.mem_cons_self).elim (pay first.1 (Or.inl rfl)) (pay first.2 (Or.inr rfl))

private theorem minimum_from_matching {g m : Edges}
    (bip : Bipartite g) (sub : m ⊆ g)
    (apart : m.Pairwise fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)
    (s : Finset Nat) (hits : edgeCover g s) (card : s.card = m.length) :
    pairMinimum g = some m.length := by
  cases answer : pairMinimum g with
  | none => exact (((pair_minimum_none g).mp answer) bip).elim
  | some n =>
    obtain ⟨⟨t,_,covers,count⟩,lower⟩ := pair_minimum_exact answer
    have atLeast := disjoint_charge m apart t (fun e he => covers e (sub he))
    have atMost := lower s hits
    have eq : n = m.length := by omega
    simp [eq]

theorem equal_cardinalities :
    head (incident (edges balanced) fourSide) fourSide = [0,1,2,3] ∧
    head (incident (edges deficient) fourSide) fourSide = [0,1,2,3] := by
  decide +kernel

theorem balanced_matching : pairMinimum (incident (edges balanced) fourSide) = some 4 := by
  let m : Edges := [(0,5),(1,6),(2,7),(3,4)]
  have apart : independent (edges balanced) fourSide = true := by decide
  have count : (head (incident (edges balanced) fourSide) fourSide).toFinset.card = m.length := by decide
  exact minimum_from_matching (m := m) (incident_bipartite apart) (by decide) (by decide)
    _ (head_covers apart) count

theorem deficient_matching : pairMinimum (incident (edges deficient) fourSide) = some 2 := by
  let m : Edges := [(0,4),(3,5)]
  let paid : Finset Nat := {3,4}
  have apart : independent (edges deficient) fourSide = true := by decide
  have hits : edgeCover (incident (edges deficient) fourSide) paid := by
    unfold edgeCover
    decide
  exact minimum_from_matching (m := m) (incident_bipartite apart) (by decide) (by decide)
    paid hits (by decide)

theorem matching_screen :
    accept (edges balanced) fourSide = some ([],4) ∧ accept (edges deficient) fourSide = none := by
  have a : independent (edges balanced) fourSide = true := by decide
  have b : independent (edges deficient) fourSide = true := by decide
  have empty : drop (edges balanced) [0,1,2,3] = [] := by decide
  constructor
  · simp only [accept,profile,a,equal_cardinalities.1,balanced_matching,empty]
    decide
  · simp only [accept,profile,b,equal_cardinalities.2,deficient_matching]
    decide

theorem qualifying_nonbipartite :
    Neighborhood.simplify (edges balanced) = none ∧ TwoSAT.solve (coloring (edges balanced)) = false := by
  decide +kernel

theorem reopened_by_matching : extra (edges balanced) = some ([],4) := by
  have ordered : vertices (edges balanced) = [2,4,5,6,3,7,0,1] := by decide
  have skip2 : probe (edges balanced) 2 = none := by decide +kernel
  have skip4 : probe (edges balanced) 4 = none := by decide +kernel
  have skip5 : probe (edges balanced) 5 = none := by decide +kernel
  have skip6 : probe (edges balanced) 6 = none := by decide +kernel
  have choice : probe (edges balanced) 3 = some ([],4) := by
    have found : neighbors (edges balanced) 3 = fourSide := by decide
    simpa [probe,found] using matching_screen.1
  simp [extra,ordered,skip2,skip4,skip5,skip6,choice]

theorem balanced_closed : close (edges balanced) = ([],4) := by
  have first : step simplify ((edges balanced,0),false) = (([],4),false) := by
    simp [step,simplify,qualifying_nonbipartite.1,reopened_by_matching]
  have last : step simplify (([],4),false) = (([],4),true) := by decide
  have frozen : step simplify (([],4),true) = (([],4),true) := rfl
  have size : (vertices (edges balanced)).length+1 = 7+2 := by decide
  have two : ((step simplify)^[2]) ((edges balanced,0),false) = (([],4),true) := by
    rw [show (2 : Nat) = 1+1 from rfl,iterate_add_apply,iterate_one,first,last]
  rw [close,run,size,iterate_add_apply,two,iterate_fixed frozen]

theorem comparison_minima :
    minimum (edges balanced) = some 4 ∧ Neighborhood.minimum (edges deficient) = some 2 := by
  have zero : Star.minimum ([] : Edges) = some 0 := by decide
  exact ⟨by simp [minimum,balanced_closed,zero],by decide +kernel⟩

def allowed : List Nat := List.range 8

theorem guarded_balanced :
    attempt (grouped balanced allowed 3,(balanced,allowed)) = some false ∧
    attempt (grouped balanced allowed 4,(balanced,allowed)) = some true := by
  have normal : normalized (balanced,allowed) = balanced := by decide
  have units : singles balanced = [] := by decide
  have rest : residual balanced [] = balanced := by decide
  have pairs : pairOnly balanced = true := by decide
  have filled : balanced.any List.isEmpty = false := by decide
  have lower : (grouped balanced allowed 3).2.2 = 3 := rfl
  have upper : (grouped balanced allowed 4).2.2 = 4 := rfl
  constructor <;> simp [attempt,within,lower,upper,normal,units,rest,pairs,filled,comparison_minima.1]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown.Coverage
