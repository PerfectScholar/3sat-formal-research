import ResidualProbeSharedSeedPairDoubleCoverNative

/-! Compare a missed crown scan with a uniquely determined double-cover reduction. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop)
open Leaves.Closure.Joint

def exampleGraph : Edges :=
  [(0,7),(0,8),(0,9),(0,10),(1,5),(1,8),(1,9),(1,10),(2,5),(2,6),(2,9),(2,10),
    (3,5),(3,6),(3,7),(3,10),(4,5),(4,6),(4,7),(4,8),(0,1)]

private def cert (j : Fin 6) : Edges :=
  lifted (match j.val with
    | 0 => [(0,7),(1,8),(2,9),(3,10),(4,6)]
    | 1 => [(0,7),(1,5),(2,9),(3,10),(4,8)]
    | 2 => [(0,8),(1,5),(2,9),(3,10),(4,6)]
    | 3 => [(0,7),(1,5),(2,9),(3,10),(4,6)]
    | 4 => [(0,7),(1,5),(2,6),(3,10),(4,8)]
    | _ => [(0,7),(1,5),(2,9),(3,6),(4,8)])

private def Apart (a b : Nat × Nat) : Prop := a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

private theorem cert_facts (j : Fin 6) : cert j ⊆ lifted exampleGraph ∧
    (cert j).Pairwise Apart ∧ (cert j).length = 10 ∧
    leftCopy (j.val+5) ∉ vertices (cert j) ∧ rightCopy (j.val+5) ∉ vertices (cert j) := by
  revert j
  unfold Apart
  decide +kernel

private theorem cover_charge (m : Edges) (apart : m.Pairwise Apart)
    (s : Finset Nat) (covers : edgeCover m s) : m.length ≤ s.card := by
  induction m generalizing s with
  | nil => simp
  | cons first tail ih =>
    obtain ⟨headOK,tailOK⟩ := List.pairwise_cons.mp apart
    have pay (x : Nat) (kind : x = first.1 ∨ x = first.2) (used : x ∈ s) :
        (first :: tail).length ≤ s.card := by
      have other : edgeCover tail (s.erase x) := by
        intro e he
        obtain ⟨a,b,c,d⟩ := headOK e he
        have notFirst : e.1 ≠ x := kind.elim (fun h => h.symm ▸ a.symm) (fun h => h.symm ▸ c.symm)
        have notSecond : e.2 ≠ x := kind.elim (fun h => h.symm ▸ b.symm) (fun h => h.symm ▸ d.symm)
        exact (covers e (List.mem_cons_of_mem _ he)).imp
          (fun h => Finset.mem_erase.mpr ⟨notFirst,h⟩) (fun h => Finset.mem_erase.mpr ⟨notSecond,h⟩)
      have bound := ih tailOK _ other
      have size := Finset.card_erase_add_one used
      simp only [List.length_cons]
      omega
    exact (covers first List.mem_cons_self).elim (pay first.1 (Or.inl rfl)) (pay first.2 (Or.inr rfl))

theorem unique_optimum {s : Finset Nat} (opt : Optimal exampleGraph s) : s = Finset.range 10 := by
  have hits : edgeCover (lifted exampleGraph) (Finset.range 10) := by unfold edgeCover; decide +kernel
  have atMost : s.card ≤ 10 := by simpa using opt.optimal _ hits
  have atLeast : 10 ≤ s.card := by
    obtain ⟨sub,apart,size,_,_⟩ := cert_facts 0
    exact size ▸ cover_charge _ apart s (fun e he => opt.hits e (sub he))
  apply Finset.eq_of_subset_of_card_le _ (by simpa using atLeast)
  intro z hz
  by_contra hb
  have floor : 10 ≤ z := by simpa [Finset.mem_range,Nat.not_lt] using hb
  have ceiling : z < 22 := by
    have all : ∀ v ∈ vertices (lifted exampleGraph),v < 22 := by decide +kernel
    exact all z (List.mem_toFinset.mp (opt.inside hz))
  let j : Fin 6 := ⟨z/2-5,by omega⟩
  obtain ⟨sub,apart,count,left,right⟩ := cert_facts j
  have neither : z ∉ vertices (cert j) := by
    have kind : z = leftCopy (j.val+5) ∨ z = rightCopy (j.val+5) := by
      dsimp [j,leftCopy,rightCopy]
      omega
    rcases kind with h | h
    · rwa [h]
    · rwa [h]
  have without : edgeCover (cert j) (s.erase z) := by
    intro e he
    have a : e.1 ≠ z := fun eq => neither (vertices_iff.mpr ⟨e,he,Or.inl eq.symm⟩)
    have b : e.2 ≠ z := fun eq => neither (vertices_iff.mpr ⟨e,he,Or.inr eq.symm⟩)
    exact (opt.hits e (sub he)).imp
      (fun h => Finset.mem_erase.mpr ⟨a,h⟩) (fun h => Finset.mem_erase.mpr ⟨b,h⟩)
  have bound := cover_charge _ apart _ without
  have lost := Finset.card_erase_add_one hz
  omega

theorem scan_misses : Neighborhood.Crown.simplify exampleGraph = none := by decide +kernel

theorem reduction_recovers : extra exampleGraph = some ([],5) := by
  let s := MatchingCover.recover (lifted exampleGraph)
  have same : s.toFinset = (List.range 10).toFinset := by
    rw [unique_optimum (recovered_optimal exampleGraph)]
    decide
  have containsEq (v : Nat) : s.contains v = (List.range 10).contains v := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,← List.mem_toFinset,same]
  have pinEq : pins exampleGraph s = pins exampleGraph (List.range 10) := by
    simp only [pins,containsEq]
  change (if (pins exampleGraph s).isEmpty then none else
    some (drop exampleGraph (pins exampleGraph s),(pins exampleGraph s).length)) = some ([],5)
  rw [pinEq]
  decide +kernel

theorem comparison : Neighborhood.Crown.simplify exampleGraph = none ∧ Exact exampleGraph 5 := by
  have empty : Exact ([] : Edges) 0 := by
    exact ⟨⟨∅,by simp,by simp [edgeCover],by simp⟩,by simp⟩
  exact ⟨scan_misses,(extra_rule reduction_recovers).exactLift empty⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Coverage
