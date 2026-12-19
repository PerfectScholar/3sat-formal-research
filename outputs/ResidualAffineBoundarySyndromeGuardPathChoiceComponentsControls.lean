import ResidualAffineBoundarySyndromeGuardPathChoiceComponentsRaw
import ResidualAffineBoundarySyndromeGuardPathOneMiddleControls

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK)
open BypassRegions (table reads reads_exact)

set_option maxHeartbeats 2300000
set_option maxRecDepth 12500

private theorem loops_only {o : Oracle} {slots : List Slot}
    (independent : ∀ p ∈ slots, ∀ q ∈ slots, p.2 ≠ q.2 → clashes o p.1 q.1 = false)
    {i j : Nat} (route : Factors.Between (skeleton o slots) i j) : i = j := by
  induction route with
  | refl => rfl
  | tail _ edge previous =>
    obtain ⟨p,hp,front⟩ := List.mem_flatMap.mp edge
    obtain ⟨q,hq,last⟩ := List.mem_flatMap.mp front
    cases test : clashes o p.1 q.1
    · simp [test] at last
    · have same : p.2 = q.2 := by
        by_contra diff
        rw [independent p hp q hq diff] at test
        contradiction
      simp only [test,ite_true,List.mem_cons,List.not_mem_nil,or_false] at last
      rw [same] at last
      rcases last with h | h <;> exact previous.trans ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)

theorem singleton_bound {o : Oracle} {f : CNF Nat}
    (independent : ∀ p ∈ f.zipIdx, ∀ q ∈ f.zipIdx, p.2 ≠ q.2 → clashes o p.1 q.1 = false) :
    sizesOK 1 (plan o f) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hg)
  apply decide_eq_true
  let shown := f.zipIdx.filter (fun q => reads (table (skeleton o f.zipIdx)) p.2 q.2)
  change (shown.map Prod.fst).length ≤ 1
  rw [List.length_map]
  have nodup : shown.Nodup := ((List.nodup_zipIdx_map_snd f).of_map Prod.snd).filter _
  have only : shown ⊆ [p] := by
    intro q hq
    obtain ⟨present,route⟩ := List.mem_filter.mp hq
    have same := loops_only independent ((reads_exact ..).mp route)
    have left := List.mem_zipIdx_iff_getElem?.mp hp
    have right := List.mem_zipIdx_iff_getElem?.mp present
    rw [← same,left] at right
    exact List.mem_singleton.mpr (Prod.ext (Option.some.inj right).symm same.symm)
  exact nodup.length_le_of_subset only

theorem run_singleton_total {o : Oracle} {raw : CNF Nat}
    (independent : ∀ p ∈ (domains o raw).zipIdx, ∀ q ∈ (domains o raw).zipIdx,
      p.2 ≠ q.2 → clashes o p.1 q.1 = false) : (run 1 o raw).isSome = true :=
  run_total (singleton_bound independent)

namespace Controls

def wide : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]

def separated : CNF Nat := [[(0,false),(9,true)],[(3,false),(9,true)]]

def joined : CNF Nat := [[(0,false),(9,true)],[(3,false),(9,false)]]

theorem same_scope :
    separated.map (List.map Prod.fst) = joined.map (List.map Prod.fst) := rfl

theorem hub_changes_coexistence :
    pinOK (build separated,[(0,true),(3,true)]) = true ∧
      pinOK (build joined,[(0,true),(3,true)]) = false := by
  decide +kernel

theorem hub_preserves_domains :
    domains (build separated) wide = wide ∧ domains (build joined) wide = wide := by
  decide +kernel

theorem hub_controls :
    (plan (build separated) wide).map List.length = [1,1] ∧
    (plan (build joined) wide).map List.length = [2] ∧
    run 1 (build separated) wide = some true ∧ run 1 (build joined) wide = none ∧
    run 2 (build joined) wide = some true := by
  decide +kernel

theorem dead_row_rejected :
    run 1 (build [[(0,false)],[(1,false)],[(2,false)]]) wide = some false := by
  decide +kernel

def doubledRaw : CNF Nat :=
  OneMiddle.Controls.raw ++ OneMiddle.Controls.raw.map (List.map fun l => (l.1 + 20,l.2))

theorem doubled_raw_previous_declines : OneMiddle.attempt 0 0 1 ([],doubledRaw) = none := by
  decide +kernel

theorem doubled_raw_immediate : attempt 0 0 1 ([],doubledRaw) = some true := by
  decide +kernel

theorem doubled_raw_solves_before_fallback (fallback : Nat) :
    solveCNF 0 0 1 fallback doubledRaw = some true := by
  simp only [solveCNF,doubled_raw_immediate,Option.orElse_some]

end Controls

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
