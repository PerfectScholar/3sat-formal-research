import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextKeys
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoControls
import BinaryCoreBarrier

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary)

set_option maxRecDepth 25000
set_option maxHeartbeats 7600000

private def guard (last : Bool) : CNF Nat :=
  [[(0,true),(3,true)],[(1,true),(3,true)],[(2,false),(3,true)],[(2,false),(3,last)]]

private def triangle : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def caseWith (last : Bool) : CNF Nat := triangle ++ guard last

theorem guard_never_uses_units (b : Bool) : ∀ r ∈ guard b, r.length = 2 := by
  intro r hr
  simp only [guard,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

theorem one_sign_changes_projection :
    (ProjectedPins.projection (guard false) [0,1,2]).length = 4 ∧
    (ProjectedPins.projection (guard true) [0,1,2]).length = 8 := by decide +kernel

theorem same_supports_one_sign :
    (caseWith false).map (List.map Prod.fst) = (caseWith true).map (List.map Prod.fst) := rfl

theorem one_sign_separates_exact_compilation :
    SourceTorso.attempt (caseWith false) = none ∧ SourceTorso.attempt (caseWith true) = none ∧
    attempt 8 (caseWith false) = some true ∧ attempt 8 (caseWith true) = none := by decide +kernel

theorem positive_case_is_satisfiable : (caseWith true).Satisfiable :=
  ⟨fun _ => true,by decide +kernel⟩

theorem open_case_lacks_binary_projection (g : CNF Nat) (width : ∀ r ∈ g, r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g [0,1,2] a ↔
      GuardedCoreProjection.Projects (caseWith true) [0,1,2] a :=
  BinaryCoreSummary.failed_no_twoCNF_projection (caseWith true) [0,1,2]
    (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> decide +kernel)
    (by decide +kernel) g width

theorem explicit_constraints_can_refute :
    attempt 8 (caseWith false ++ [[(0,false)],[(1,false)]]) = some false := by decide +kernel

private def sixPortsBody : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(2,false),(3,true),(4,true)],[(3,false),(5,true),(0,true)]]

private def falsify (v : Nat) : CNF Nat := [[(v,false),(6,true)],[(v,false),(6,false)]]

private def sixPortsBase : CNF Nat :=
  [[(0,true),(6,true)],[(1,true),(6,true)]] ++ [2,3,4,5].flatMap falsify

private def sixPortsCase : CNF Nat := sixPortsBody ++ sixPortsBase

private def point (a b : Bool) (v : Nat) : Bool :=
  if v = 0 then a else if v = 1 then b else v == 6

private theorem six_base_binary : ProjectedPins.Binary sixPortsBase := by
  intro r hr
  have result : sixPortsBase.all (fun c => decide (c.length ≤ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp result r hr)

private theorem six_base_forces {a : Nat → Bool} (model : sixPortsBase.eval a = true)
    {v : Nat} (inside : v ∈ [2,3,4,5]) : a v = false := by
  have used (sign : Bool) : [(v,false),(6,sign)] ∈ sixPortsBase := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨v,inside,by cases sign <;> simp [falsify]⟩
  have t := (CNF.eval_eq_true_iff _ _).mp model _ (used true)
  have f := (CNF.eval_eq_true_iff _ _).mp model _ (used false)
  cases hv : a v <;> cases h6 : a 6 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,hv,h6] at t f ⊢

private theorem six_determines : Determines sixPortsBase [0,1,2,3,4,5] [0,1] := by
  intro a b ha hb same v hv
  by_cases key : v ∈ [0,1]
  · exact same v key
  · have hv' : v ∈ [2,3,4,5] :=
      (List.mem_append.mp (show v ∈ [0,1] ++ [2,3,4,5] from hv)).resolve_left key
    exact (six_base_forces ha hv').trans (six_base_forces hb hv').symm

theorem six_ports_four_phases :
    (boundary (binaryRows sixPortsCase).distinctVars (sixPortsBody.distinctVars)).length = 6 ∧
    (ProjectedPins.projection sixPortsBase [0,1,2,3,4,5]).length = 4 := by
  refine ⟨by decide +kernel,Nat.le_antisymm (projection_keys_count six_base_binary six_determines) ?_⟩
  let pins (a b : Bool) := [0,1,2,3,4,5].map fun v => (v,point a b v)
  let samples := [pins false false,pins false true,pins true false,pins true true]
  have listed (a b : Bool) : pins a b ∈ ProjectedPins.projection sixPortsBase [0,1,2,3,4,5] :=
    (ProjectedPins.projection_exact six_base_binary _ _).mpr
      ⟨point a b,by cases a <;> cases b <;> decide +kernel,rfl⟩
  have included : samples ⊆ ProjectedPins.projection sixPortsBase [0,1,2,3,4,5] := by
    intro row hr
    simp only [samples,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact listed _ _
  have distinct : samples.Nodup := by decide +kernel
  exact distinct.length_le_of_subset included

theorem six_ports_accept :
    SourceTorso.attempt sixPortsCase = none ∧ attempt 4 sixPortsCase = some true := by
  refine ⟨by decide +kernel,?_⟩
  have scaffold : binaryRows sixPortsCase = sixPortsBase := by decide +kernel
  have width := (SourceBackdoor.narrow_iff sixPortsCase).mp (by decide +kernel)
  let live := regions (ternary sixPortsCase)
  let scope (b : SourceBackdoor.Names) := boundary (binaryRows sixPortsCase).distinctVars b
  have scopes : live.all (fun b => ((scope b).all fun v => ([0,1,2,3,4,5] : List Nat).contains v) &&
      ([0,1] : List Nat).all (scope b).contains) = true := by
    decide +kernel
  have scanned : live.all (fun b =>
      (SourceBackdoor.choose (TwoTerminal.localRows (ternary sixPortsCase) b)).isSome) = true := by
    decide +kernel
  have keyLaw (b : SourceBackdoor.Names) (hb : b ∈ live) :
      ∃ ks : SourceBackdoor.Names, ks ⊆ scope b ∧ ks.length ≤ 2 ∧
        Determines (binaryRows sixPortsCase) (scope b) ks := by
    have checked : (scope b).all (fun v => ([0,1,2,3,4,5] : List Nat).contains v) = true ∧
        ([0,1] : List Nat).all (scope b).contains = true := by
      simpa only [Bool.and_eq_true] using List.all_eq_true.mp scopes b hb
    refine ⟨[0,1],fun v hv => List.contains_iff_mem.mp (List.all_eq_true.mp checked.2 v hv),by decide,?_⟩
    rw [scaffold]
    exact fun a a' ma mb agree v hv => six_determines a a' ma mb agree v
      (List.contains_iff_mem.mp (List.all_eq_true.mp checked.1 v hv))
  have hits (b : SourceBackdoor.Names) (hb : b ∈ live) :
      ∃ xs, SourceBackdoor.choose (TwoTerminal.localRows (ternary sixPortsCase) b) = some xs := by
    have yes := List.all_eq_true.mp scanned b hb
    cases found : SourceBackdoor.choose (TwoTerminal.localRows (ternary sixPortsCase) b) with
    | none => simp [found] at yes
    | some xs => exact ⟨xs,rfl⟩
  obtain ⟨g,found⟩ := compile_of_binary_keys (by decide : 4 ≤ 4) width keyLaw hits
  have computed : attempt 4 sixPortsCase = some (Cslib.Complexity.TwoSAT.solve g) := by simp [attempt,found]
  have yes := (attempt_exact computed).mpr ⟨point true false,by decide +kernel⟩
  exact computed.trans (congrArg some yes)

theorem original_third_port_recovered :
    attempt 8 (SourceTorso.fixture false ++ [[(3,true)]]) = some true := by
  let f := SourceTorso.fixture false ++ [[(3,true)]]
  let base := binaryRows f
  let triples := ternary f
  let live := regions triples
  let scope (block : SourceBackdoor.Names) := boundary base.distinctVars block
  let keys (block : SourceBackdoor.Names) := (scope block).filter (· != 3)
  have width := (SourceBackdoor.narrow_iff f).mp (by decide +kernel)
  have counts : live.all (fun b => decide ((keys b).length ≤ 2)) = true := by decide +kernel
  have available : live.all (fun b => (SourceBackdoor.choose (TwoTerminal.localRows triples b)).isSome) = true := by
    decide +kernel
  have forced {a : Nat → Bool} (yes : base.eval a = true) : a 3 = true := by
    have unit : [(3,true)] ∈ base := by decide +kernel
    have value := (CNF.eval_eq_true_iff _ _).mp yes _ unit
    simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff] using value
  have keyLaw (b : SourceBackdoor.Names) (hb : b ∈ live) :
      ∃ ks : SourceBackdoor.Names, ks ⊆ scope b ∧ ks.length ≤ 2 ∧ Determines base (scope b) ks := by
    refine ⟨keys b,(List.filter_sublist).subset,of_decide_eq_true (List.all_eq_true.mp counts b hb),?_⟩
    intro a a' ma mb agree v hv
    by_cases same : v = 3
    · subst v
      exact (forced ma).trans (forced mb).symm
    · exact agree v (List.mem_filter.mpr ⟨hv,bne_iff_ne.mpr same⟩)
  have hits (b : SourceBackdoor.Names) (hb : b ∈ live) :
      ∃ xs, SourceBackdoor.choose (TwoTerminal.localRows triples b) = some xs := by
    have yes := List.all_eq_true.mp available b hb
    cases found : SourceBackdoor.choose (TwoTerminal.localRows triples b) with
    | none => simp [found] at yes
    | some xs => exact ⟨xs,rfl⟩
  obtain ⟨g,found⟩ := compile_of_binary_keys (cap := 8) (by decide) width keyLaw hits
  have computed : attempt 8 f = some (Cslib.Complexity.TwoSAT.solve g) := by simp [attempt,found]
  have yes := (attempt_exact computed).mpr SourceTorso.third_port_declines.2
  exact computed.trans (congrArg some yes)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
