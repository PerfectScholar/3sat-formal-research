import ResidualBorrowedCoverNeighborhoodCutNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative representative_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk Arc walk_eq)

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000

abbrev Indexed := Job × Nat
abbrev Marked := Job × Nat
abbrev Edges := List (Nat × Nat)

def blocked (table : Rows) (a b : Job) : Bool :=
  ((leftKey a != leftKey b) && (rightKey a == rightKey b)) || disagrees table a b

theorem blocked_iff {table : Rows} {a b : Job} :
    blocked table a b = true ↔
      leftKey a ≠ leftKey b ∧ (rightKey a = rightKey b ∨ clash table a.1 b.1 = true) := by
  simp only [blocked,disagrees,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  tauto

def edgesFrom (table : Rows) (entries : List Indexed) (a : Indexed) : Edges :=
  (entries.filter fun b => blocked table a.1 b.1).map fun b => (a.2,b.2)

def edges (table : Rows) (entries : List Indexed) : Edges :=
  entries.flatMap (edgesFrom table entries)

theorem edge_exact {table : Rows} {entries : List Indexed} {u v : Nat} :
    (u,v) ∈ edges table entries ↔
      ∃ a ∈ entries, ∃ b ∈ entries, a.2 = u ∧ b.2 = v ∧ blocked table a.1 b.1 = true := by
  constructor
  · intro seen
    obtain ⟨a,ha,line⟩ := List.mem_flatMap.mp seen
    obtain ⟨b,hb,same⟩ := List.mem_map.mp line
    exact ⟨a,ha,b,(List.mem_filter.mp hb).1,congrArg Prod.fst same,congrArg Prod.snd same,
      (List.mem_filter.mp hb).2⟩
  · rintro ⟨a,ha,b,hb,rfl,rfl,found⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,found⟩,rfl⟩⟩

def label (labels : Edges) (entries : List Indexed) : List Marked :=
  entries.map fun a => (a.1,lookup labels a.2)

def prepare (table : Rows) (entries : List Indexed) : List Marked :=
  label (aliases (edges table entries)) entries

theorem label_preserves_jobs (labels : Edges) (entries : List Indexed) :
    (label labels entries).map Prod.fst = entries.map Prod.fst := by
  simp [label,List.map_map,Function.comp_def]

def pairCheck (table : Rows) (a b : Marked) : Bool :=
  (leftKey a.1 == leftKey b.1) || ((a.2 == b.2) == blocked table a.1 b.1)

def check (table : Rows) (entries : List Marked) : Bool :=
  entries.all fun a => entries.all (pairCheck table a)

def Represents (table : Rows) (entries : List Indexed) (color : Nat → Nat) : Prop :=
  ∀ a ∈ entries, ∀ b ∈ entries, leftKey a.1 ≠ leftKey b.1 →
    (color a.2 = color b.2 ↔ blocked table a.1 b.1 = true)

def Checked (table : Rows) (entries : List Marked) : Prop :=
  ∀ a ∈ entries, ∀ b ∈ entries, leftKey a.1 ≠ leftKey b.1 →
    (a.2 = b.2 ↔ blocked table a.1 b.1 = true)

theorem check_exact {table : Rows} {entries : List Marked} :
    check table entries = true ↔ Checked table entries := by
  simp only [check,List.all_eq_true,pairCheck,Bool.or_eq_true,beq_iff_eq,Checked]
  constructor
  · intro hit a ha b hb apart
    exact beq_iff_eq.symm.trans (Bool.eq_iff_iff.mp ((hit a ha b hb).resolve_left apart))
  · intro hit a ha b hb
    by_cases same : leftKey a.1 = leftKey b.1
    · exact Or.inl same
    · exact Or.inr (Bool.eq_iff_iff.mpr (beq_iff_eq.trans (hit a ha b hb same)))

theorem label_exact {table : Rows} {labels : Edges} {entries : List Indexed} :
    Checked table (label labels entries) ↔ Represents table entries (lookup labels) := by
  constructor
  · intro fit a ha b hb apart
    exact fit _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) apart
  · intro fit a ha b hb apart
    unfold label at ha hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact fit x hx y hy apart

theorem blocked_forces_eq {table : Rows} {entries : List Indexed} {a b : Indexed}
    (ha : a ∈ entries) (hb : b ∈ entries) (found : blocked table a.1 b.1 = true) :
    representative (edges table entries) a.2 = representative (edges table entries) b.2 :=
  (representative_exact ..).mpr (.single ((Or.inl (edge_exact.mpr ⟨a,ha,b,hb,rfl,rfl,found⟩)) :
    CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Arc (edges table entries) a.2 b.2))

theorem any_representation_merges {table : Rows} {entries : List Indexed} {color : Nat → Nat}
    (fit : Represents table entries color) {u v : Nat}
    (connected : Walk (edges table entries) u v) : color u = color v := by
  have arc {u v} (seen : (u,v) ∈ edges table entries) : color u = color v := by
    obtain ⟨a,ha,b,hb,rfl,rfl,found⟩ := edge_exact.mp seen
    exact (fit a ha b hb (blocked_iff.mp found).1).mpr found
  exact walk_eq color (fun _ _ e => e.elim arc (fun rev => (arc rev).symm)) connected

theorem discovers_exactly {table : Rows} {entries : List Indexed} :
    check table (prepare table entries) = true ↔ ∃ color, Represents table entries color := by
  rw [check_exact]
  change Checked table (label (aliases (edges table entries)) entries) ↔ _
  rw [label_exact]
  constructor
  · exact fun fit => ⟨_,fit⟩
  · rintro ⟨color,fit⟩ a ha b hb apart
    change (representative (edges table entries) a.2 = representative (edges table entries) b.2 ↔ _)
    refine ⟨fun same => (fit a ha b hb apart).mp
       (any_representation_merges fit ((representative_exact ..).mp same)),
      blocked_forces_eq ha hb⟩

theorem compatible_endpoints_obstruction {table : Rows} {entries : List Indexed} {a b c : Indexed}
    (ha : a ∈ entries) (hb : b ∈ entries) (hc : c ∈ entries)
    (first : blocked table a.1 b.1 = true) (second : blocked table b.1 c.1 = true)
    (cross : leftKey a.1 ≠ leftKey c.1) (endpoints : blocked table a.1 c.1 = false) :
    check table (prepare table entries) = false := by
  apply Bool.eq_false_of_not_eq_true
  rintro ready
  obtain ⟨color,fit⟩ := discovers_exactly.mp ready
  have e₁ := (fit a ha b hb (blocked_iff.mp first).1).mpr first
  have e₂ := (fit b hb c hc (blocked_iff.mp second).1).mpr second
  exact Bool.false_ne_true (endpoints.symm.trans ((fit a ha c hc cross).mp (e₁.trans e₂)))

#print axioms blocked_iff
#print axioms any_representation_merges
#print axioms discovers_exactly
#print axioms compatible_endpoints_obstruction

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey
