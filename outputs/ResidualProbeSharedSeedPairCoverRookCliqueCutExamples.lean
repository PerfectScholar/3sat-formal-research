import ResidualProbeSharedSeedPairCoverRookCliqueCut

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookCliqueCut.Examples

open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (listScore listScore_eq score)
open CliqueRungs (edgeIn)

private def pentagon : Edges := [(1,2),(2,3),(3,4),(4,5),(5,1)]
private def prices : Edges := [(1,6),(2,1),(3,4),(4,1),(5,2)]
private def small (budget : Nat) : WeightedQuery := ((pentagon,prices),budget)

private def leftPetal : Edges := [(1,3),(3,4),(4,5),(5,2),(2,1)]
private def rightPetal : Edges := [(6,8),(8,9),(9,10),(10,7),(7,6)]
private def leftNames : List Nat := [1,2,3,4,5]
private def rightNames : List Nat := [6,7,8,9,10]
private def joined : Edges := leftPetal ++ rightPetal ++ [(1,6),(1,7),(2,6),(2,7)]
private def shared : List Nat := RookRecovery.star joined (1,6)
private def joint (budget : Nat) : WeightedQuery := ((joined,(vertices joined).map (fun v => (v,1))),budget)

set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

private theorem fits_from_check {g : Edges} {cs : RookLayout.Layout} (checked : RookLayout.check g cs = true) :
    RookLayout.FitsLayout g cs := by
  have good := RookLayout.check_good checked
  exact ⟨good.1,good.2.1,fun _ h => RookLayout.checked_input checked h,
    fun _ ha _ hb h => RookLayout.checked_conflict checked ha hb h⟩

theorem pentagon_singleton (budget : Nat) : (attempt (small budget) [1]).isSome = true := by
  let cs : RookLayout.Layout := [(2,(0,0)),(3,(0,1)),(4,(1,1)),(5,(1,2))]
  have checked : RookLayout.check (Pivot.drop pentagon [1]) cs = true := by decide +kernel
  have good : clique pentagon [1] = true := by decide +kernel
  exact attempt_available good (fits_from_check checked)

theorem shared_four : shared.length = 4 := by decide +kernel

theorem shared_is_candidate : shared ∈ cuts joined := by
  have edge : (1,6) ∈ joined := by decide +kernel
  have there : shared ∈ RookRecovery.stars joined :=
    List.mem_dedup.mpr (List.mem_map_of_mem edge)
  simp [cuts,there]

theorem shared_available (budget : Nat) : (attempt (joint budget) shared).isSome = true := by
  let cs : RookLayout.Layout := [(3,(0,0)),(4,(0,1)),(5,(1,1)),(8,(2,2)),(9,(2,3)),(10,(3,3))]
  have checked : RookLayout.check (Pivot.drop joined shared) cs = true := by decide +kernel
  have good : clique joined shared = true := by decide +kernel
  exact attempt_available good (fits_from_check checked)

private theorem surviving_petal {v : Nat} (hv : v ∈ vertices joined) :
    Pivot.drop (Pivot.drop joined [v]) rightNames = leftPetal ∨
    Pivot.drop (Pivot.drop joined [v]) leftNames = rightPetal := by
  have tests : (vertices joined).all (fun v =>
      (Pivot.drop (Pivot.drop joined [v]) rightNames == leftPetal) ||
      (Pivot.drop (Pivot.drop joined [v]) leftNames == rightPetal)) = true := by decide +kernel
  simpa only [Bool.or_eq_true,beq_iff_eq] using List.all_eq_true.mp tests v hv

private theorem petal_not_fitting {g : Edges} (bad : RookRecovery.recover g = none)
    {cs : RookLayout.Layout} (fit : RookLayout.FitsLayout g cs) : False := by
  obtain ⟨_,h,_⟩ := RookRecovery.recover_available fit
  simp [bad] at h

private def rootCycle : Edges := [(0,2),(2,4),(4,6),(6,8),(0,8)]

private theorem odd_root {g : Edges}
    (listed : rootCycle.all (RookLayout.places (RookRecovery.root g)).contains = true) :
    RookRecovery.recover g = none := by
  let es := RookLayout.places (RookRecovery.root g)
  have uncolorable : ¬ Bipartite es := by
    rintro ⟨color,ok⟩
    have unlike {a b : Nat} (h : (a,b) ∈ rootCycle) : color a ≠ color b :=
      ok _ (List.contains_iff_mem.mp (List.all_eq_true.mp listed _ h))
    have c01 := unlike (a := 0) (b := 2) (by decide)
    have c12 := unlike (a := 2) (b := 4) (by decide)
    have c23 := unlike (a := 4) (b := 6) (by decide)
    have c34 := unlike (a := 6) (b := 8) (by decide)
    have c40 := unlike (a := 0) (b := 8) (by decide)
    have same04 : color 0 = color 4 := by
      rw [Bool.eq_not_of_ne c01,Bool.eq_not_of_ne c12,Bool.not_not]
    have same48 : color 4 = color 8 := by
      rw [Bool.eq_not_of_ne c23,Bool.eq_not_of_ne c34,Bool.not_not]
    exact c40 (same04.trans same48)
  have failed : Cslib.Complexity.TwoSAT.solve (coloring es) = false := Bool.eq_false_iff.mpr
    (fun h => uncolorable ((recognizes_bipartite es).mp h))
  dsimp [es] at failed
  simp [RookRecovery.recover,failed]

private theorem left_bad : RookRecovery.recover leftPetal = none := odd_root (by decide +kernel)

private theorem right_bad : RookRecovery.recover rightPetal = none := odd_root (by decide +kernel)

theorem no_singleton_after_join {v : Nat} (hv : v ∈ vertices joined) :
    prepare (Pivot.drop joined [v]) = none := by
  cases built : prepare (Pivot.drop joined [v]) with
  | none => rfl
  | some cs =>
    have fit := prepare_exact built
    rcases surviving_petal hv with left | right
    · exact (petal_not_fitting left_bad (left ▸ clip_fits fit rightNames)).elim
    · exact (petal_not_fitting right_bad (right ▸ clip_fits fit leftNames)).elim

private def separate : Edges := leftPetal ++ rightPetal

private theorem commute_drop (g : Edges) (a b : List Nat) :
    Pivot.drop (Pivot.drop g a) b = Pivot.drop (Pivot.drop g b) a := by
  simp only [Pivot.drop,List.filter_filter]
  apply List.filter_congr
  intro e _
  exact Bool.and_comm ..

private theorem keep_petal {g : Edges} {region cut : List Nat}
    (endpoints : g.all (fun e => region.contains e.1 && region.contains e.2) = true)
    (avoid : ∀ v ∈ region, v ∉ cut) : Pivot.drop g cut = g := by
  apply List.filter_eq_self.mpr
  intro e he
  have both : e.1 ∈ region ∧ e.2 ∈ region := by simpa using List.all_eq_true.mp endpoints e he
  simp [avoid _ both.1,avoid _ both.2]

theorem separates_the_obstructions {cut : List Nat} (ok : clique separate cut = true) :
    prepare (Pivot.drop separate cut) = none := by
  have cross : leftNames.all (fun x => rightNames.all (fun y => (x != y) && !edgeIn separate (x,y))) = true := by
    decide +kernel
  by_cases hitsLeft : ∃ x ∈ leftNames, x ∈ cut
  · obtain ⟨x,hx,xc⟩ := hitsLeft
    have avoidRight : ∀ v ∈ rightNames, v ∉ cut := by
      intro y hy yc
      have absent : x ≠ y ∧ ¬ ((x,y) ∈ separate ∨ (y,x) ∈ separate) := by
        simpa [CliqueRungs.edgeIn] using List.all_eq_true.mp (List.all_eq_true.mp cross x hx) y hy
      exact absent.2 (clique_exact.mp ok x xc y yc absent.1)
    have leftRemoved : Pivot.drop separate leftNames = rightPetal := by decide +kernel
    have anchored : Pivot.drop (Pivot.drop separate cut) leftNames = rightPetal := by
      rw [commute_drop,leftRemoved,keep_petal (region := rightNames) (by decide +kernel) avoidRight]
    cases h : prepare (Pivot.drop separate cut) with
    | none => rfl
    | some cs => exact (petal_not_fitting right_bad (anchored ▸ clip_fits (prepare_exact h) leftNames)).elim
  · have avoidLeft : ∀ v ∈ leftNames, v ∉ cut := fun v hv vc => hitsLeft ⟨v,hv,vc⟩
    have rightRemoved : Pivot.drop separate rightNames = leftPetal := by decide +kernel
    have anchored : Pivot.drop (Pivot.drop separate cut) rightNames = leftPetal := by
      rw [commute_drop,rightRemoved,keep_petal (region := leftNames) (by decide +kernel) avoidLeft]
    cases h : prepare (Pivot.drop separate cut) with
    | none => rfl
    | some cs => exact (petal_not_fitting left_bad (anchored ▸ clip_fits (prepare_exact h) rightNames)).elim

theorem declines_separate (budget : Nat) : solve ((separate,[]),budget) = none := by
  cases h : solve ((separate,[]),budget) with
  | none => rfl
  | some b =>
    have decided : (solve ((separate,[]),budget)).isSome = true := by simp only [h,Option.isSome_some]
    obtain ⟨cut,_,isClique,cs,fits⟩ := (solve_recognizes ((separate,[]),budget)).mp decided
    have available := prepare_available fits
    change (prepare (Pivot.drop separate cut)).isSome = true at available
    simp only [separates_the_obstructions isClique,Option.isSome_none,Bool.false_eq_true] at available

private def verifies (q : WeightedQuery) (xs : List Nat) : Bool :=
  decide (listScore q.1.2 xs ≤ q.2) && q.1.1.all (fun e => xs.contains e.1 || xs.contains e.2)

private def reference (q : WeightedQuery) : Bool := (vertices q.1.1).sublists'.any (verifies q)

private theorem verifies_exact (q : WeightedQuery) {xs : List Nat} (unique : xs.Nodup) :
    verifies q xs = true ↔ score q.1.2 xs.toFinset ≤ q.2 ∧ edgeCover q.1.1 xs.toFinset := by
  simp [verifies,listScore_eq _ unique,edgeCover]

private theorem reference_exact (q : WeightedQuery) : reference q = true ↔ weightedWithin q := by
  rw [reference,List.any_eq_true]
  constructor
  · rintro ⟨xs,seen,yes⟩
    have unique := (List.mem_sublists'.mp seen).nodup (List.nodup_dedup _)
    obtain ⟨cost,hit⟩ := (verifies_exact q unique).mp yes
    exact ⟨xs.toFinset,hit,cost⟩
  · rintro ⟨s,hit,cost⟩
    let xs := (vertices q.1.1).filter (fun x => decide (x ∈ s))
    have sub : xs.Sublist (vertices q.1.1) := List.filter_sublist
    have unique := sub.nodup (List.nodup_dedup _)
    have subCover : xs.toFinset ⊆ s := by
      intro v hv
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
    have allEdges : edgeCover q.1.1 xs.toFinset := by
      intro e he
      have l := vertices_iff.mpr ⟨e,he,.inl rfl⟩
      have r := vertices_iff.mpr ⟨e,he,.inr rfl⟩
      exact (hit e he).imp (fun h => by simp [xs,l,h]) (fun h => by simp [xs,r,h])
    have lower : score q.1.2 xs.toFinset ≤ score q.1.2 s := Finset.sum_le_sum_of_subset subCover
    exact ⟨xs,List.mem_sublists'.mpr sub,(verifies_exact q unique).mpr ⟨lower.trans cost,allEdges⟩⟩

private theorem result_of_candidate {q : WeightedQuery} {cut : List Nat}
    (mem : cut ∈ cuts q.1.1) (ok : (attempt q cut).isSome = true) :
    solve q = some (reference q) := by
  cases h : solve q with
  | none =>
    have absent := List.findSome?_eq_none_iff.mp h cut mem
    simp [absent] at ok
  | some b => exact congrArg some (Bool.eq_iff_iff.mpr ((solve_exact h).trans (reference_exact q).symm))

theorem pentagon_budget (budget : Nat) : solve (small budget) = some (reference (small budget)) := by
  have found : [1] ∈ cuts pentagon := by decide +kernel
  exact result_of_candidate found (pentagon_singleton budget)

theorem joined_budget (budget : Nat) : solve (joint budget) = some (reference (joint budget)) :=
  result_of_candidate shared_is_candidate (shared_available budget)

theorem pentagon_accepts : solve (small 4) = some true := (pentagon_budget 4).trans (by decide +kernel)

theorem pentagon_rejects : solve (small 3) = some false := (pentagon_budget 3).trans (by decide +kernel)

theorem joined_accepts : solve (joint 6) = some true := (joined_budget 6).trans (by decide +kernel)

theorem joined_rejects : solve (joint 5) = some false := (joined_budget 5).trans (by decide +kernel)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookCliqueCut.Examples
