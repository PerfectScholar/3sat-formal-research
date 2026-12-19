import ResidualProbeSharedSeedPairCoverFrontierNative

/-! Revisit the failed one-vertex cases with different exposed saving choices. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier

open Cslib.Logic.PL Cslib.Complexity
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (score)

theorem unavoidable_choice {rows summary : Choices} {r : Choice} (h : r ∈ frontier rows)
    (replay : ∀ o d, Saves summary o d ↔ Saves rows o d) :
    ∃ s ∈ summary, s.1.toFinset = r.1.toFinset ∧ s.2 = r.2 := by
  obtain ⟨_,positive,noBetter⟩ := mem_frontier.mp h
  have this : Saves rows r.1.toFinset r.2 := .inr
    ⟨r,(mem_frontier.mp h).1,Finset.Subset.rfl,le_rfl⟩
  obtain ⟨s,hs,subset,gain⟩ := ((replay _ _).mpr this).resolve_left (by omega)
  have self : Saves summary s.1.toFinset s.2 := .inr ⟨s,hs,Finset.Subset.rfl,le_rfl⟩
  obtain ⟨v,hv,included,up⟩ := ((replay _ _).mp self).resolve_left (by omega)
  have dom : Dominates v r := ⟨included.trans subset,gain.trans up⟩
  have reverse : Dominates r v := Classical.byContradiction (fun missing => noBetter v hv ⟨dom,missing⟩)
  exact ⟨s,hs,Finset.Subset.antisymm subset (reverse.1.trans included),Nat.le_antisymm (up.trans reverse.2) gain⟩

namespace Coverage

private abbrev region := CoverPlateau.Coverage.region

def firstQuery : WeightedQuery := CoverPlateau.Coverage.query 1

def secondQuery (k : Nat) : WeightedQuery :=
  (([(0,1),(1,2),(2,3),(0,4),(1,4),(2,4),(0,5),(2,5),(1,6),(2,6),(4,5)],
    firstQuery.1.2),k)

def transformed (q : WeightedQuery) : WeightedQuery :=
  let p := prepare 4 q region
  rewrite q region (label p.2 (nextName q.1.1)) p.1

theorem first_choices :
    (prepare 4 firstQuery region).1 = 3 ∧
    (prepare 4 firstQuery region).2.length = 1 ∧
    ((prepare 4 firstQuery region).2.map (fun r => (r.1.toFinset,r.2))).toFinset =
      {({4,6},1)} := by
  decide +kernel

theorem old_failure_now_contracts :
    CoverPlateau.offer 4 firstQuery region = none ∧
    offer 4 firstQuery region = some (transformed firstQuery) ∧
    (vertices (transformed firstQuery).1.1).length = 4 ∧ weightedWithin (transformed firstQuery) := by
  have applied : offer 4 firstQuery region = some (transformed firstQuery) := by decide +kernel
  exact ⟨CoverPlateau.Coverage.missed_boundary,applied,by decide +kernel,
    (offer_exact applied).mp CoverPlateau.Coverage.opposite_answers.2⟩

theorem second_choices :
    CoverPlateau.offer 4 (secondQuery 2) region = none ∧
    WeightedTwins.close (secondQuery 2) = secondQuery 2 ∧
    (prepare 4 (secondQuery 2) region).1 = 3 ∧
    (prepare 4 (secondQuery 2) region).2.length = 2 ∧
    ((prepare 4 (secondQuery 2) region).2.map (fun r => (r.1.toFinset,r.2))).toFinset =
      {({4,5},1),({4,6},1)} := by
  decide +kernel

private theorem prepared_rows (cap : Nat) (q : WeightedQuery) (xs : List Nat) :
    (prepare cap q xs).2 = frontier (savingsRows cap q xs) := rfl

theorem second_choices_required {summary : Choices}
    (exactCosts : ∀ outside d, Saves summary outside d ↔ Saves (savingsRows 4 (secondQuery 2) region) outside d) :
    ∃ a ∈ summary, ∃ b ∈ summary, a ≠ b ∧
      a.1.toFinset = ({4,5} : Finset Nat) ∧ b.1.toFinset = ({4,6} : Finset Nat) ∧ a.2 = 1 ∧ b.2 = 1 := by
  let table := savingsRows 4 (secondQuery 2) region
  have membership (p : Finset Nat × Nat) (h : p ∈ ({({4,5},1),({4,6},1)} : Finset (Finset Nat × Nat))) :
      ∃ r ∈ frontier table, (r.1.toFinset,r.2) = p := by
    have eq := second_choices.2.2.2.2
    rw [prepared_rows] at eq
    have inside : p ∈ ((frontier table).map (fun r => (r.1.toFinset,r.2))).toFinset := by
      dsimp only [table]
      rw [eq]
      exact h
    exact List.mem_map.mp (List.mem_toFinset.mp inside)
  have necessary (key : Finset Nat) (h : (key,1) ∈ ({({4,5},1),({4,6},1)} : Finset (Finset Nat × Nat))) :
      ∃ r ∈ summary, r.1.toFinset = key ∧ r.2 = 1 := by
    obtain ⟨r,hr,eq⟩ := membership (key,1) h
    obtain ⟨s,hs,setEq,costEq⟩ := unavoidable_choice hr exactCosts
    exact ⟨s,hs,setEq.trans (congrArg Prod.fst eq),costEq.trans (congrArg Prod.snd eq)⟩
  obtain ⟨a,ha,ac,aw⟩ := necessary {4,5} (by decide)
  obtain ⟨b,hb,bc,bw⟩ := necessary {4,6} (by decide)
  refine ⟨a,ha,b,hb,?_,ac,bc,aw,bw⟩
  intro eq
  have different : ({4,5} : Finset Nat) ≠ {4,6} := by decide
  exact different (ac.symm.trans ((congrArg (fun x : Choice => x.1.toFinset) eq).trans bc))

private theorem positive_edge {q : WeightedQuery} {a b : Nat} (edge : (a,b) ∈ q.1.1)
    (left : 0 < TwinQuotient.readWeight q.1.2 a) (right : 0 < TwinQuotient.readWeight q.1.2 b)
    (low : q.2 = 0) : ¬ weightedWithin q := by
  rintro ⟨s,cover,cost⟩
  have bound {v : Nat} (hv : v ∈ s) : TwinQuotient.readWeight q.1.2 v ≤ score q.1.2 s :=
    Finset.single_le_sum (f := TwinQuotient.readWeight q.1.2) (fun _ _ => Nat.zero_le _) hv
  change score q.1.2 s ≤ q.2 at cost
  have zero : score q.1.2 s ≤ 0 := low ▸ cost
  rcases cover _ edge with ha | hb
  · exact Nat.not_lt_of_ge zero (left.trans_le (bound ha))
  · exact Nat.not_lt_of_ge zero (right.trans_le (bound hb))

private theorem second_zero_residual : ¬ weightedWithin (transformed (secondQuery 1)) := by
  apply positive_edge (a := 7) (b := 8) <;> decide +kernel

theorem second_contracts :
    offer 4 (secondQuery 2) region = some (transformed (secondQuery 2)) ∧
    (vertices (transformed (secondQuery 2)).1.1).length = 5 ∧
    weightedWithin (secondQuery 2) ∧ ¬ weightedWithin (secondQuery 1) := by
  have applied : offer 4 (secondQuery 2) region = some (transformed (secondQuery 2)) := by decide +kernel
  have lower : offer 4 (secondQuery 1) region = some (transformed (secondQuery 1)) := by decide +kernel
  refine ⟨applied,by decide +kernel,?_,?_⟩
  · refine ⟨{0,2,4,6},?_,by decide +kernel⟩
    unfold edgeCover
    decide +kernel
  · exact fun yes => second_zero_residual ((offer_exact lower).mp yes)

theorem larger_frontier_rejected :
    let q := CoverPlateau.Coverage.jointQuery
    (prepare 4 q region).2.length = 5 ∧ offer 4 q region = none := by
  decide +kernel

theorem second_discovered : (discover 4 (secondQuery 2)).isSome = true := by
  apply discover_available (xs := region) (next := transformed (secondQuery 2))
  · intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by simpa [region,CoverPlateau.Coverage.region] using hx) with
      rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
  · exact second_contracts.1

end Coverage

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier
