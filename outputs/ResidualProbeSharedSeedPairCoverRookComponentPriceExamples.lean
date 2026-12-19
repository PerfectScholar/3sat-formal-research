import ResidualProbeSharedSeedPairCoverRookComponentPrice
import ResidualProbeSharedSeedPairCoverRookCliqueCutExamples
import ResidualProbeSharedSeedPairCoverAdditiveCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookComponentPrice.Examples

open TwinQuotient (weightedWithin)
open RookCliqueCut (clique_exact cuts)
open RookLayout (FitsLayout)

private def leftCycle : Edges := [(1,3),(3,4),(4,5),(5,2),(2,1)]
private def rightCycle : Edges := [(6,8),(8,9),(9,10),(10,7),(7,6)]
private def separate : Edges := leftCycle ++ rightCycle
private def big : Nat := 2^40
private def prices : Edges := [(1,1),(2,1),(3,1),(4,1),(5,1),(6,big),(7,big),(8,big),(9,big),(10,big)]

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem fits_from_check {g : Edges} {cs : RookLayout.Layout} (h : RookLayout.check g cs = true) :
    FitsLayout g cs := by
  have good := RookLayout.check_good h
  exact ⟨good.1,good.2.1,fun _ he => RookLayout.checked_input h he,
    fun _ ha _ hb yes => RookLayout.checked_conflict h ha hb yes⟩

private theorem price_from_threshold {p : Input} {n : Nat} {cut : List Nat} (positive : 0 < n)
    (listed : cut ∈ cuts p.1) (trial : (RookCliqueCut.attempt (p,n) cut).isSome = true)
    (yes : weightedWithin (p,n)) (no : ¬ weightedWithin (p,n-1)) : localMinimum p = some n := by
  cases localPrice : localMinimum p with
  | none =>
    have noAnswer := (local_none p n).mp localPrice
    have absent := List.findSome?_eq_none_iff.mp noAnswer cut listed
    simp [absent] at trial
  | some c =>
    have upper := (local_exact localPrice n).mpr yes
    have lower : ¬ c ≤ n-1 := fun h => no ((local_exact localPrice (n-1)).mp h)
    have equal : c = n := by omega
    exact congrArg some equal

theorem left_price : localMinimum (leftCycle,prices) = some 3 := by
  let cs : RookLayout.Layout := [(3,(0,0)),(4,(0,1)),(5,(1,1)),(2,(1,2))]
  have cert : RookLayout.check (Pivot.drop leftCycle [1]) cs = true := by decide +kernel
  have trial : (RookCliqueCut.attempt ((leftCycle,prices),3) [1]).isSome = true :=
    RookCliqueCut.attempt_available (by decide +kernel) (fits_from_check cert)
  have yes : CoverAdditive.whole 5 ((leftCycle,prices),3) = some true := by decide +kernel
  have no : CoverAdditive.whole 5 ((leftCycle,prices),2) = some false := by decide +kernel
  exact price_from_threshold (by decide) (by decide +kernel) trial
    ((CoverAdditive.whole_exact yes).mp rfl)
    (fun h => Bool.false_ne_true ((CoverAdditive.whole_exact no).mpr h))

theorem right_price : localMinimum (rightCycle,prices) = some (3*big) := by
  let cs : RookLayout.Layout := [(8,(0,0)),(9,(0,1)),(10,(1,1)),(7,(1,2))]
  have cert : RookLayout.check (Pivot.drop rightCycle [6]) cs = true := by decide +kernel
  have trial : (RookCliqueCut.attempt ((rightCycle,prices),3*big) [6]).isSome = true :=
    RookCliqueCut.attempt_available (by decide +kernel) (fits_from_check cert)
  have yes : CoverAdditive.whole 5 ((rightCycle,prices),3*big) = some true := by decide +kernel
  have no : CoverAdditive.whole 5 ((rightCycle,prices),3*big-1) = some false := by decide +kernel
  exact price_from_threshold (by decide) (by decide +kernel) trial
    ((CoverAdditive.whole_exact yes).mp rfl)
    (fun h => Bool.false_ne_true ((CoverAdditive.whole_exact no).mpr h))

private theorem separated_split : Components.split separate = [leftCycle,rightCycle] ∨
    Components.split separate = [rightCycle,leftCycle] := by decide +kernel

theorem separate_price : minimum (separate,prices) = some (3+3*big) := by
  rcases separated_split with first | second
  · simp [minimum,first,left_price,right_price,Components.sumCosts]
  · simp [minimum,second,left_price,right_price,Components.sumCosts,Nat.add_comm]

theorem separate_accepts : solve ((separate,prices),3+3*big) = some true := by
  simp [solve,separate_price]

theorem separate_rejects : solve ((separate,prices),3+3*big-1) = some false := by
  rw [solve,separate_price]
  decide +kernel

theorem old_declines_separate (budget : Nat) : RookCliqueCut.solve ((separate,prices),budget) = none := by
  cases decision : RookCliqueCut.solve ((separate,prices),budget) with
  | none => rfl
  | some b =>
    have available : (RookCliqueCut.solve ((separate,prices),budget)).isSome = true := by
      simp only [decision,Option.isSome_some]
    obtain ⟨cut,_,good,cs,fits⟩ := (RookCliqueCut.solve_recognizes ((separate,prices),budget)).mp available
    have built := RookCliqueCut.prepare_available fits
    change (RookCliqueCut.prepare (Pivot.drop separate cut)).isSome = true at built
    have none : RookCliqueCut.prepare (Pivot.drop separate cut) = none :=
      RookCliqueCut.Examples.separates_the_obstructions good
    simp [none] at built

private def connected : Edges := separate ++ [(1,11),(6,11)]

private def withoutHub (cut : List Nat) : List Nat := cut.filter (· != 11)

private theorem mem_withoutHub {cut : List Nat} {v : Nat} :
    v ∈ withoutHub cut ↔ v ∈ cut ∧ v ≠ 11 := by simp [withoutHub]

private theorem same_clique {cut : List Nat} (good : RookCliqueCut.clique connected cut = true) :
    RookCliqueCut.clique separate (withoutHub cut) = true := by
  apply clique_exact.mpr
  intro x hx y hy apart
  obtain ⟨hx₁,hx₂⟩ := mem_withoutHub.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_withoutHub.mp hy
  rcases clique_exact.mp good x hx₁ y hy₁ apart with forward | backward
  · exact .inl (by simpa [connected,hy₂] using forward)
  · exact .inr (by simpa [connected,hx₂] using backward)

private theorem removeHub (cut : List Nat) :
    Pivot.drop (Pivot.drop connected cut) [11] = Pivot.drop separate (withoutHub cut) := by
  have commute : Pivot.drop (Pivot.drop connected cut) [11] =
      Pivot.drop (Pivot.drop connected [11]) cut := by
    simp only [Pivot.drop,List.filter_filter]
    exact List.filter_congr (fun _ _ => Bool.and_comm ..)
  have strip : Pivot.drop connected [11] = separate := by decide +kernel
  rw [commute,strip]
  unfold Pivot.drop
  apply List.filter_congr
  intro e he
  have endpoints : separate.all (fun e => e.1 != 11 && e.2 != 11) = true := by decide +kernel
  have missing : e.1 ≠ 11 ∧ e.2 ≠ 11 := by simpa using List.all_eq_true.mp endpoints e he
  have same (v : Nat) (other : v ≠ 11) : (withoutHub cut).contains v = cut.contains v := by
    apply Bool.eq_iff_iff.mpr
    simp [mem_withoutHub,other]
  rw [same _ missing.1,same _ missing.2]

private theorem no_connected_cut {cut : List Nat} {cs : RookLayout.Layout}
    (ok : RookCliqueCut.clique connected cut = true) (fits : FitsLayout (Pivot.drop connected cut) cs) : False := by
  have chopped := RookCliqueCut.clip_fits fits [11]
  rw [removeHub] at chopped
  have available := RookCliqueCut.prepare_available chopped
  have none : RookCliqueCut.prepare (Pivot.drop separate (withoutHub cut)) = none :=
    RookCliqueCut.Examples.separates_the_obstructions (same_clique ok)
  simp [none] at available

theorem connected_boundary (budget : Nat) : solve ((connected,prices),budget) = none := by
  have only : Components.split connected = [connected] := by decide +kernel
  have miss : RookCliqueCut.solve ((connected,prices),budget) = none := by
    cases old : RookCliqueCut.solve ((connected,prices),budget) with
    | none => rfl
    | some b =>
      have available : (RookCliqueCut.solve ((connected,prices),budget)).isSome = true := by
        simp only [old,Option.isSome_some]
      obtain ⟨cut,_,good,cs,fit⟩ := (RookCliqueCut.solve_recognizes ((connected,prices),budget)).mp available
      exact (no_connected_cut good fit).elim
  have bad := (minimum_none (connected,prices) budget).mpr ⟨connected,by simp [only],miss⟩
  simp [solve,bad]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookComponentPrice.Examples
