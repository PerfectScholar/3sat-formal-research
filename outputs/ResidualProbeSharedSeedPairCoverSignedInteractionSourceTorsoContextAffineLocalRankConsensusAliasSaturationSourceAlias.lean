import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSourceReports
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationUnanimous

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1600000
attribute [local irreducible] ProjectedPins.viable

def gateLink : Link := (4,3,false)
def gateLiteral : Literal Nat := (5,true)

private theorem exterior_equates {a : Nat → Bool} (h : exterior.eval a = true) :
    a 6 = a 3 ∧ a 7 = a 4 := by
  have links : star.eval a = true ∧ (equation (6,3,false)).eval a = true ∧
      (equation (7,4,false)).eval a = true := by
    simpa only [exterior,joins,CNF.eval_append,Bool.and_eq_true] using h
  exact ⟨(equation_exact _ _).mp links.2.1,(equation_exact _ _).mp links.2.2⟩

private theorem equal_after_bridge {a : Nat → Bool}
    (h : (restricted exterior gateLink).eval a = true) : a 6 = a 7 := by
  obtain ⟨visible,bridge⟩ := (restricted_exact exterior gateLink a).mp h
  obtain ⟨left,right⟩ := exterior_equates visible
  change a 4 = a 3 at bridge
  exact left.trans (bridge.symm.trans right.symm)

private theorem gate_literal_inside {r : Report} (ports : r.1 = gatePorts) :
    gateLiteral.1 ∈ (transform exterior gateLink r).1 := by
  change gateLiteral.1 ∈ r.1.map (fun v => (substitution gateLink v).1)
  rw [ports]
  decide +kernel

private theorem accepts_witnessed_stamp {b : Batch} {r : Report} {s : Pins} {a : Nat → Bool}
    (ready : Ready b) (used : r ∈ b.2) (accepted : s ∈ r.2.2)
    (agrees : ∀ l ∈ s, a l.1 = l.2) : s = stamp r.1 a := by
  obtain ⟨w,_,shape⟩ := (ProjectedPins.projection_exact ready.1 r.1 s).mp
    (((ready.2 r used).1 s).mp ((ready.2 r used).2 accepted))
  unfold stamp
  rw [shape]
  apply List.map_congr_left
  intro v hv
  have row : (v,w v) ∈ r.1.map (fun x => (x,w x)) := List.mem_map_of_mem hv
  have pinned := agrees (v,w v) (shape.symm ▸ row)
  exact Prod.ext rfl (pinned.symm)

private theorem gated_witness {a : Nat → Bool} (h : a 5 = true) :
    gateLiteral ∈ (stamp gatePorts a).map (SignedPropagationSubstitution.rename (substitution gateLink)) := by
  have used : (5,a 5) ∈ stamp gatePorts a :=
    List.mem_map_of_mem (by decide : 5 ∈ gatePorts)
  rw [h] at used
  exact List.mem_map.mpr ⟨(5,true),used,rfl⟩

private theorem viable_witness {a : Nat → Bool}
    (thin : ProjectedPins.Binary (restricted exterior gateLink))
    (h : (restricted exterior gateLink).eval a = true) :
    ProjectedPins.viable (restricted exterior gateLink) (stamp gatePorts a) = true := by
  refine (ProjectedPins.viable_exact thin _).mpr ⟨a,h,?_⟩
  intro l used
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem source_alias_found {released : Bool} {batch : Batch}
    (collected : collect 2 8 (source released) = some batch) :
    Alias.find batch = some gateLink := by
  obtain ⟨first,tail,order,wrote⟩ := collected_first collected
  have base := (collected_gate collected).1
  have binary : ProjectedPins.Binary exterior := by
    rw [←base]
    exact (collect_spec collected).1.1
  have localEmpty : (piece (source released) [3,4]).2 = [] := by
    cases released <;> decide +kernel
  have localBinary : ProjectedPins.Binary (piece (source released) [3,4]).2 := by
    intro row used
    simp [localEmpty] at used
  have ports : first.1 = [3,4] := (observe_data wrote).1
  have directEq : direct gateLink first = true := by
    have data := observe_ready wrote binary
    apply List.all_eq_true.mpr
    intro s accepted
    have feasible := data.2 accepted
    rw [data.1] at feasible
    obtain ⟨a,ha,shape⟩ := (ProjectedPins.projection_exact binary first.1 s).mp feasible
    have acceptedStamp : stamp first.1 a ∈ first.2.2 := by
      rw [shape] at accepted
      exact accepted
    have extension := (observe_exact wrote binary localBinary ha).mp acceptedStamp
    obtain ⟨w,parity,_,agrees⟩ := extension
    have fixed := parity ⟨[3,4],false⟩ (by cases released <;> decide +kernel)
    have same : w 4 = w 3 := by
      simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at fixed
      cases h3 : w 3 <;> cases h4 : w 4 <;> simp only [h3,h4] at fixed <;>
        first | rfl | exact False.elim ((of_decide_eq_false (by decide +kernel)) fixed)
    have pair : a 4 = a 3 :=
      (agrees 4 (by decide)).symm.trans (same.trans (agrees 3 (by decide)))
    rw [shape,ports]
    have read : reads gateLink (stamp [3,4] a) (a 3) = true := by
      change ((stamp [3,4] a).contains (4,a 3) &&
        (stamp [3,4] a).contains (3,a 3)) = true
      have pin : (4,a 4) ∈ stamp [3,4] a := List.mem_map_of_mem (by decide : 4 ∈ ([3,4] : Names))
      rw [pair] at pin
      exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr pin,List.contains_iff_mem.mpr
        (List.mem_map_of_mem (by decide : 3 ∈ ([3,4] : Names)))⟩
    change (reads gateLink (stamp [3,4] a) false || reads gateLink (stamp [3,4] a) true) = true
    rw [Bool.or_eq_true]
    cases bit : a 3 with
    | false => exact Or.inl (by simpa only [bit] using read)
    | true => exact Or.inr (by simpa only [bit] using read)
  have seen : seenDirect batch gateLink = true :=
    List.any_eq_true.mpr ⟨first,order.symm ▸ List.mem_cons_self,directEq⟩
  have candidates : localPairs batch = [gateLink,(4,3,true)] ++ tail.flatMap (fun r => pairs r.1) := by
    rw [localPairs,order,List.flatMap_cons,ports]
    rfl
  simp [Alias.find,candidates,seen]

theorem source_bridge_learns {batch : Batch}
    (collected : collect 2 8 (source false) = some batch) :
    ∃ r ∈ batch.2, gateLiteral ∈ reportForced (merge batch gateLink).1
      (transform batch.1 gateLink r) := by
  obtain ⟨base,r,used,ports,gateLaw⟩ := collected_gate_exact collected
  have ready := (collect_spec collected).1
  have thin : ProjectedPins.Binary (restricted exterior gateLink) := by
    rw [←base]
    exact restricted_binary ready.1 _
  have live : ∃ p ∈ r.2.2, ProjectedPins.viable (restricted batch.1 gateLink) p = true := by
    let a := ([0,5] : Names).contains
    have feasible : (restricted exterior gateLink).eval a = true := by decide +kernel
    have accepted := (gateLaw a ((restricted_exact exterior gateLink a).mp feasible).1).mpr
      (by decide +kernel)
    refine ⟨stamp r.1 a,accepted,?_⟩
    rw [base,ports]
    exact viable_witness thin feasible
  have inside : gateLiteral.1 ∈ (transform batch.1 gateLink r).1 := by
    rw [base]
    exact gate_literal_inside ports
  refine ⟨r,used,(wakes_exactly_when_no_counterphase_survives ready used
    (by decide +kernel) live inside).mpr ?_⟩
  intro s accepted viable
  rw [base] at viable
  obtain ⟨a,holds,agrees⟩ := (ProjectedPins.viable_exact thin s).mp viable
  have same := accepts_witnessed_stamp ready used accepted agrees
  have gate := (gateLaw a ((restricted_exact exterior gateLink a).mp holds).1).mp (same ▸ accepted)
  have unit : a 5 = true := by
    rw [equal_after_bridge holds] at gate
    simpa using gate
  rw [same,ports]
  exact gated_witness unit

theorem source_bridge_counterphase {batch : Batch}
    (collected : collect 2 8 (source true) = some batch) :
    ∃ r ∈ batch.2, gateLiteral ∉ reportForced (merge batch gateLink).1
      (transform batch.1 gateLink r) := by
  obtain ⟨base,r,used,ports,gateLaw⟩ := collected_gate_exact collected
  have ready := (collect_spec collected).1
  have thin : ProjectedPins.Binary (restricted exterior gateLink) := by
    rw [←base]
    exact restricted_binary ready.1 _
  let a := ([0] : Names).contains
  have feasible : (restricted exterior gateLink).eval a = true := by decide +kernel
  have accepted := (gateLaw a ((restricted_exact exterior gateLink a).mp feasible).1).mpr
    (by decide +kernel)
  have survives : ProjectedPins.viable (restricted batch.1 gateLink) (stamp r.1 a) = true := by
    rw [base,ports]
    exact viable_witness thin feasible
  have inside : gateLiteral.1 ∈ (transform batch.1 gateLink r).1 := by
    rw [base]
    exact gate_literal_inside ports
  refine ⟨r,used,?_⟩
  intro learned
  have appears := (wakes_exactly_when_no_counterphase_survives ready used
    (by decide +kernel) ⟨_,accepted,survives⟩ inside).mp learned _ accepted survives
  rw [ports] at appears
  exact (by decide +kernel : gateLiteral ∉
    (stamp gatePorts a).map (SignedPropagationSubstitution.rename (substitution gateLink))) appears

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl
