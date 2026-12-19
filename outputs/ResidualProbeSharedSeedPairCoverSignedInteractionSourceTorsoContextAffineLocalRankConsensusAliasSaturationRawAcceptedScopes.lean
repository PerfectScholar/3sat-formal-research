import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawFirstSteps
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationModelTrace
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationControls
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderGrouped

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.SemanticSupport
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CoverEliminate.Order.Blocks (Together)

set_option maxHeartbeats 350000
attribute [local irreducible] learn Alias.find next ProjectedPins.viable Tables.decide

def choiceNames : Names := [0,1,2]
def hubNames : Names := [3,6,7]
def liveNames : Names := choiceNames ++ hubNames
def models : List Names := [[0,5],[1,5],[2,5],[0,3,4,5,6,7]]

def grouping (v : Nat) : Bool := hubNames.contains v
def groupNames : Bool → Names
  | true => hubNames
  | false => choiceNames

theorem choice_disjoint {v : Nat} (h : v ∈ choiceNames) : grouping v = false := by
  have checked : choiceNames.all (fun x => !grouping x) = true := by decide +kernel
  have found := List.all_eq_true.mp checked v h
  cases status : grouping v <;> simp [status] at found ⊢

def hubFrame (b : CNF Nat) : Prop := ∀ r ∈ b, ∀ l ∈ r, l.1 ∈ hubNames

structure Grouped (b : Batch) : Prop where
  ready : Ready b
  frame : hubFrame b.1
  scopes : ∀ r ∈ b.2, r.1 ⊆ choiceNames ∨ r.1 ⊆ hubNames
  choice : ∃ r ∈ b.2, r.1 = choiceNames
  models : ∀ a ∈ models, Model b a.contains

theorem concrete_ready : Ready (SourceControl.concrete false) :=
  (collect_spec (raw_concrete_collected false)).1

theorem mid_ready : Ready (mid false) :=
  (next_spec concrete_ready (raw_first_move false)).1

theorem root_model {a : Names} (used : a ∈ models) : Model (SourceControl.concrete false) a.contains := by
  have checked : models.all (checks (SourceControl.concrete false)) = true := by decide +kernel
  exact model_of_check (List.all_eq_true.mp checked a used)

theorem mid_model {a : Names} (used : a ∈ models) : Model (mid false) a.contains :=
  next_preserves_model concrete_ready (raw_first_move false) (root_model used)

private theorem only_gate_unit {l : Literal Nat} (used : l ∈ learn (mid false)) :
    l = SourceControl.gateLiteral := by
  have bound : (Closure.names (mid false)).all (fun n => Decidable.decide (n < 8)) = true := by
    decide +kernel
  let live := Closure.learned_names mid_ready used
  let v : Fin 8 := ⟨l.1,of_decide_eq_true (List.all_eq_true.mp bound l.1 live)⟩
  have checked : (List.finRange 8).all (fun i => [false,true].all (fun b =>
      if (i.val,b) = SourceControl.gateLiteral then true
      else models.any (fun a => a.contains i.val == !b))) = true := by decide +kernel
  by_contra different
  have discovered := checked_bits (checked_indices checked v) l.2
  have opposite : models.any (fun a => a.contains l.1 == !l.2) = true := by
    simpa [v,show (l.1,l.2) ≠ SourceControl.gateLiteral from different] using discovered
  obtain ⟨a,ha,hbit⟩ := List.any_eq_true.mp opposite
  have conflict := (learns_only_fixed (mid_model ha) used).symm.trans (beq_iff_eq.mp hbit)
  cases h : l.2 <;> rw [h] at conflict <;> cases conflict

private theorem mid_restrict :
    compact (mid false) = Consensus.restrict (mid false) (learn (mid false)) := by
  have noCollision : FloodClosure.collision (learn (mid false)) = false := by
    apply Bool.eq_false_iff.mpr
    intro conflict
    obtain ⟨l,hl,opponent⟩ := List.any_eq_true.mp conflict
    have same := only_gate_unit hl
    have other := only_gate_unit (List.contains_iff_mem.mp opponent)
    rw [same] at other
    have impossible : ((5,false) : Literal Nat) = (5,true) := other
    cases impossible
  have nonempty : (learn (mid false)).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    exact List.not_mem_nil ((List.isEmpty_iff.mp empty) ▸ source_forces_after_alias)
  simp [compact,noCollision,nonempty]

private theorem restrict_frame (pins : Pins) {base : CNF Nat} (safe : hubFrame base) :
    hubFrame (base.restrictList pins) := by
  induction pins generalizing base with
  | nil => exact safe
  | cons l rest ih =>
    apply ih
    intro row used lit inRow
    obtain ⟨old,hr,_,rfl⟩ := CNF.mem_restrict.mp used
    exact safe old hr lit (List.mem_filter.mp inRow).1

private theorem no_gate_name {n : Nat} (present : n ∈ (learn (mid false)).map Prod.fst) : n = 5 := by
  obtain ⟨p,yes,rfl⟩ := List.mem_map.mp present
  exact congrArg Prod.fst (only_gate_unit yes)

private theorem gate_name_present : 5 ∈ (learn (mid false)).map Prod.fst :=
  List.mem_map_of_mem source_forces_after_alias

private theorem mid_scopes :
    (mid false).2.map Prod.fst = [[3,3],[6,7,5],choiceNames] := by decide +kernel

theorem after_unit : Grouped (compact (mid false)) := by
  refine ⟨(next_spec mid_ready raw_second_move).1,?_,?_,?_,
    fun a ha => next_preserves_model mid_ready raw_second_move (mid_model ha)⟩
  · rw [mid_restrict]
    change hubFrame ((mid false).1.restrictList (learn (mid false)))
    cases listed : learn (mid false) with
    | nil => exact (List.not_mem_nil (listed ▸ source_forces_after_alias)).elim
    | cons p rest =>
      have same := only_gate_unit (listed.symm ▸ List.mem_cons_self : p ∈ learn (mid false))
      rw [same,CNF.restrictList_cons]
      apply restrict_frame
      have checked : ((mid false).1.restrict 5 true).all (fun row =>
          row.all (fun l => hubNames.contains l.1)) = true := by decide +kernel
      exact fun r hr l hl =>
        List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) l hl)
  · rw [mid_restrict]
    intro report used
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp used
    have raw : old.1 ∈ [[3,3],[6,7,5],choiceNames] := mid_scopes ▸ List.mem_map_of_mem seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at raw
    rcases raw with pair | gate | choice
    · right
      intro name live
      have prior := (List.mem_filter.mp live).1
      rw [pair] at prior
      have equal : name = 3 := by simpa using prior
      simp [hubNames,equal]
    · right
      intro name live
      obtain ⟨prior,away⟩ := List.mem_filter.mp live
      rw [gate] at prior
      simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
      rcases prior with rfl | rfl | rfl
      · decide
      · decide
      · change (!((learn (mid false)).map Prod.fst).contains 5) = true at away
        have appears : ((learn (mid false)).map Prod.fst).contains 5 = true :=
          List.contains_iff_mem.mpr gate_name_present
        rw [appears] at away
        cases away
    · left
      intro name live
      exact choice ▸ (List.mem_filter.mp live).1
  · rw [mid_restrict]
    have listed : choiceNames ∈ (mid false).2.map Prod.fst := by rw [mid_scopes]; simp
    obtain ⟨r,used,scope⟩ := List.mem_map.mp listed
    refine ⟨_,List.mem_map_of_mem used,?_⟩
    change r.1.filter (fun n => !(List.map Prod.fst (learn (mid false))).contains n) = choiceNames
    rw [scope]
    apply List.filter_eq_self.mpr
    intro v seen
    have different : v ≠ 5 := by simp [choiceNames] at seen; omega
    have absent : ((learn (mid false)).map Prod.fst).contains v = false := by
      apply Bool.eq_false_iff.mpr
      intro found
      exact different (no_gate_name (List.contains_iff_mem.mp found))
    rw [absent]
    rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
