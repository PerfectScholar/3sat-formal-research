import ResidualAffineBoundarySyndromeGuardReachNative
import ResidualAffineBoundarySyndromeChartPathBarrierRealize

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier (sourceRow sourceCNF sourceCNF_exact)

set_option maxHeartbeats 2100000
set_option maxRecDepth 17000

private abbrev guard : Literal Nat := (0,true)

theorem path_row_decodes (m i : Nat) :
    ∃ e : Edge, parse [0] (sourceRow m i) = some (some guard,e) := by
  by_cases first : i = 0
  · subst i
    exact ⟨(0,3),rfl⟩
  · by_cases last : i+1 = m
    · exact ⟨(i+2,1),by
        simp [sourceRow,first,last,parse,emit,exterior,interior,box,guard]⟩
    · exact ⟨(i+2,i+1+2),by
        simp [sourceRow,first,last,parse,emit,exterior,interior,box,guard,
          ImplicationDiscovery.identify,ImplicationDiscovery.orient,tagEdge]⟩

theorem path_valid (m : Nat) : valid [0] (sourceCNF m) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  obtain ⟨e,hit⟩ := path_row_decodes m i
  simp [hit]

private theorem path_tags {m : Nat} {w : Wire}
    (mem : w ∈ decoded [0] (sourceCNF m)) : w.1 = some guard := by
  obtain ⟨c,hc,found⟩ := decoded_mem.mp mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  obtain ⟨e,hit⟩ := path_row_decodes m i
  exact congrArg Prod.fst (Option.some.inj (found.symm.trans hit))

private theorem path_guard_in {m : Nat} (wide : 3 ≤ m) : guard ∈ guards (decoded [0] (sourceCNF m)) := by
  have source : sourceRow m 0 ∈ sourceCNF m :=
    List.mem_map_of_mem (List.mem_range.mpr (by omega))
  obtain ⟨e,parsed⟩ := path_row_decodes m 0
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨(some guard,e),decoded_mem.mpr ⟨_,source,parsed⟩,by simp⟩

private theorem path_active (m : Nat) (mask : Literal Nat → Bool) :
    let ws := decoded [0] (sourceCNF m)
    active ws mask = if mask guard then full ws else [] := by
  dsimp only
  have all (w : Wire) (inGraph : w ∈ decoded [0] (sourceCNF m)) :
      on mask w.1 = mask guard := by
    rw [path_tags inGraph]
    rfl
  unfold active
  rw [show (decoded [0] (sourceCNF m)).filter (fun e => on mask e.1) =
      (decoded [0] (sourceCNF m)).filter (fun _ => mask guard) from List.filter_congr all]
  cases mask guard <;> simp [full]

private theorem no_empty : ¬ ReachEnd [] := by
  apply (reach_iff_no_model []).not.mpr
  exact not_not_intro ⟨fun v => v == 0,rfl,rfl,by simp [Respects]⟩

theorem path_projection {m : Nat} (wide : 3 ≤ m) :
    project [0] (sourceCNF m) = some [[guard]] := by
  let f := sourceCNF m
  let ws := decoded [0] f
  have fullWalk : ReachEnd (full ws) := by
    by_contra no
    have missing : ¬ ReachEnd (active ws (fun l => !l.eval (fun _ => false))) :=
      fun h => no (reach_mono (active_subset_full ..) h)
    obtain ⟨b,agree,sat⟩ := (decode_exact (path_valid m) (fun _ => false)).mp missing
    have off : false = b 0 := agree _ List.mem_cons_self
    have pay := (sourceCNF_exact wide b).mp sat
    exact Bool.noConfusion (off.trans pay)
  have law (flag : Literal Nat → Bool) :
      ReachEnd (active ws flag) ↔ ∀ l ∈ ([guard] : Clause Nat), flag l = true := by
    rw [path_active m flag]
    cases enabled : flag guard <;> simp [enabled,no_empty]
    exact fullWalk
  have tag := path_guard_in wide
  have chosen := summary_complete (ws := ws) (cs := [guard]) (by simpa using tag) law
  have uniqueLabel (l : Literal Nat) (hl : l ∈ guards ws) : l = guard := by
    obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hl)
    have same := path_tags hw
    rw [same] at used
    simpa using used
  have possible : guard ∈ mandatory ws := by
    apply mandatory_mem.mpr
    refine ⟨tag,?_⟩
    rw [without_active,law]
    simp
  have singleton : mandatory ws = [guard] := by
    have noDup : (mandatory ws).Nodup := (List.nodup_dedup _).filter _
    have all (l : Literal Nat) (hl : l ∈ mandatory ws) : l = guard :=
      uniqueLabel l (List.mem_filter.mp hl).1
    cases t : mandatory ws with
    | nil => simp [t] at possible
    | cons l ls =>
      have hl := all l (t ▸ List.mem_cons_self)
      subst l
      cases ls with
      | nil => rfl
      | cons r rest =>
        have hr := all r (t ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        subst r
        exact ((List.nodup_cons.mp (t ▸ noDup)).1 List.mem_cons_self).elim
  change project [0] f = some [[guard]]
  have ready : valid [0] f = true := path_valid m
  simp only [project,ready,ite_true]
  exact chosen.trans (congrArg (fun c : Clause Nat => some [c]) singleton)

theorem path_attempt {m : Nat} (wide : 3 ≤ m) :
    attempt ([],sourceCNF m) = some true := by
  let f := sourceCNF m
  have used : 0 ∈ f.vars := by
    refine CNF.mem_vars.mpr ⟨sourceRow m 0,List.mem_map_of_mem (List.mem_range.mpr (by omega)),true,?_⟩
    simp [sourceRow]
  have known : some 0 ∈ candidates f := List.mem_cons_of_mem _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used))
  have found : project (names [] (some 0)) f = some [[guard]] := path_projection wide
  have yes := attempt_discovers (q := ([],f)) known found
  cases h : attempt ([],f) with
  | none => simp [h] at yes
  | some b =>
    have meaning := attempt_exact h
    have sat : Satisfiable ([],f) := ⟨fun _ => true,by simp [AffineSystem.Holds],
      (sourceCNF_exact wide _).mpr rfl⟩
    exact congrArg some (meaning.mpr sat)

theorem path_solve_before_fusion {m : Nat} (wide : 3 ≤ m) (cap : Nat) :
    solveCNF cap (sourceCNF m) = some true := by
  simp only [solveCNF,path_attempt wide,Option.orElse_some]

def branches (last : Nat) : CNF Nat :=
  [[(0,true),(10,true)],[(0,true),(11,true)],[(1,true),(10,false)],[(last,true),(11,false)]]

theorem common_guards_contract :
    project [0,1,2] (branches 1) = some [[(0,true),(1,true)]] := by
  decide +kernel

theorem distinct_alternatives_declined : project [0,1,2] (branches 2) = none := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.Controls
