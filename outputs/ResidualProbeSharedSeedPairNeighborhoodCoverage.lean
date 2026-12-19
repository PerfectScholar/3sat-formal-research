import ResidualProbeSharedSeedPairNeighborhoodNative

/-! A shared witness can exhaust a clique. Reversing the rule fails on a high-degree split graph. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)
open Pivot (drop drop_iff neighbors neighbors_iff Exact)

theorem clique_batch {es : Edges} {u : Nat} (seen : u ∈ vertices es)
    (loopless : ∀ x,(x,x) ∉ es)
    (clique : ∀ a ∈ vertices es,∀ b ∈ vertices es,a ≠ b → a ∈ neighbors es b) :
    drop es (targets es u) = [] ∧ (targets es u).length+1 = (vertices es).length := by
  have target (v : Nat) : v ∈ targets es u ↔ v ≠ u ∧ v ∈ vertices es := by
    constructor
    · intro hv
      exact ⟨(target_iff.mp hv).1.symm,(List.mem_filter.mp hv).1⟩
    · rintro ⟨different,member⟩
      refine target_iff.mpr ⟨different.symm,fun h => loopless u ((neighbors_iff.mp h).elim id id),?_⟩
      intro x located
      have active : x ∈ vertices es := (List.mem_cons.mp located).elim (fun eq => eq.symm ▸ seen)
        (fun h => (List.mem_filter.mp h).1)
      by_cases eq : x = v
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons.mpr (Or.inr (clique x active v member eq))
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a,b⟩ kept
    obtain ⟨original,noA,noB⟩ := drop_iff.mp kept
    have aVertex : a ∈ vertices es := vertices_iff.mpr ⟨(a,b),original,Or.inl rfl⟩
    have bVertex : b ∈ vertices es := vertices_iff.mpr ⟨(a,b),original,Or.inr rfl⟩
    have aEq : a = u := Classical.not_not.mp (fun h => noA ((target _).mpr ⟨h,aVertex⟩))
    have bEq : b = u := Classical.not_not.mp (fun h => noB ((target _).mpr ⟨h,bVertex⟩))
    subst a
    subst b
    exact loopless u original
  · have erase : (targets es u).toFinset = (vertices es).toFinset.erase u := by
      ext v
      simp only [List.mem_toFinset,Finset.mem_erase,target]
    have count := Finset.card_erase_add_one (List.mem_toFinset.mpr seen)
    rw [← erase] at count
    have old : (vertices es).toFinset.card = (vertices es).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    have new : (targets es u).toFinset.card = (targets es u).length :=
      List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)
    simpa only [old,new] using count

theorem clique_extra {es : Edges} {u : Nat} (seen : u ∈ vertices es)
    (loopless : ∀ x,(x,x) ∉ es)
    (clique : ∀ a ∈ vertices es,∀ b ∈ vertices es,a ≠ b → a ∈ neighbors es b)
    (size : 2 ≤ (vertices es).length) :
    extra es = some ([],(vertices es).length-1) := by
  cases pick : chooseWitness es with
  | none =>
    have empty : targets es u = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun v h => (witness_none _).mp pick u seen v (target_iff.mp h))
    have impossible := (clique_batch seen loopless clique).2
    rw [empty] at impossible
    simp at impossible
    omega
  | some v =>
    have active : v ∈ vertices es := List.mem_of_find?_eq_some pick
    obtain ⟨gone,count⟩ := clique_batch active loopless clique
    have price : (targets es v).length = (vertices es).length-1 := by omega
    simp [extra,pick,gone,price]

def splitGraph : Groups :=
  [[0,1],[0,2],[1,2]] ++ [0,1,2].flatMap (fun x => [3,4,5,6].map (fun y => [x,y]))

theorem high_degree_control :
    Joint.simplify (edges splitGraph) = none ∧
    check (edges splitGraph) 3 0 = true ∧ check (edges splitGraph) 0 3 = false ∧
    neighbors (edges splitGraph) 3 = neighbors (edges splitGraph) 4 ∧
    targets (edges splitGraph) 3 = [0,1,2] := by
  decide +kernel

theorem split_packets :
    close (edges splitGraph) = ([],3) ∧
    close (drop (edges splitGraph) [3]) = ([],3) := by
  decide +kernel

theorem inclusion_direction_matters :
    minimum (edges splitGraph) = some 3 ∧
    (minimum (drop (edges splitGraph) [3])).map (1+·) = some 4 := by
  have zero : Star.minimum ([] : Edges) = some 0 := by decide
  simp [minimum,split_packets.1,split_packets.2,zero]

theorem wrong_direction_no_optimum :
    ∀ s : Finset Nat,edgeCover (edges splitGraph) s → 3 ∈ s → 4 ≤ s.card := by
  have reducedAnswer : minimum (drop (edges splitGraph) [3]) = some 3 := by
    have zero : Star.minimum ([] : Edges) = some 0 := by decide
    simp [minimum,split_packets.2,zero]
  have inside : 3 ∈ vertices (edges splitGraph) := by decide
  obtain ⟨_,lower⟩ := Pivot.force_exact (force := [3]) (by simp) (by simpa) (minimum_exact reducedAnswer)
  exact fun s cover has => lower s cover (by simpa)

def cliqueEight : Edges :=
  (List.range 8).flatMap fun a => ((List.range 8).filter fun b => decide (a < b)).map (a,·)

theorem shared_witness_eight :
    Joint.simplify cliqueEight = none ∧
    targets cliqueEight 0 = [1,2,3,4,5,6,7] ∧
    extra cliqueEight = some ([],7) ∧ close cliqueEight = ([],7) := by
  decide +kernel

def allowed : List Nat := List.range 7

theorem guarded_split :
    attempt (grouped splitGraph allowed 2,(splitGraph,allowed)) = some false ∧
    attempt (grouped splitGraph allowed 3,(splitGraph,allowed)) = some true := by
  have normal : normalized (splitGraph,allowed) = splitGraph := by decide
  have units : singles splitGraph = [] := by decide
  have rest : residual splitGraph [] = splitGraph := by decide
  have pairs : pairOnly splitGraph = true := by decide
  have filled : splitGraph.any List.isEmpty = false := by decide
  have lower : (grouped splitGraph allowed 2).2.2 = 2 := rfl
  have upper : (grouped splitGraph allowed 3).2.2 = 3 := rfl
  constructor <;> simp [attempt,within,lower,upper,normal,units,rest,pairs,filled,inclusion_direction_matters.1]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Coverage
