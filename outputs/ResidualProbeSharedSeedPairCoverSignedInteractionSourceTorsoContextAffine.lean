import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineTables
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextHorn

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open ScopeAffineSamples (visible board AffineReads)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open TwoTerminal (localRows mem_local)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.AffineAbsorption (State)

set_option maxHeartbeats 1500000

def budget (base f : CNF Nat) : Nat := base.length + f.length + 1

def inspect (base f : CNF Nat) (ports : Names) : Option ScopeTable :=
  (read (budget base f) base f ports).bind fun table => check ports table.1 table.2

theorem inspect_data {base f : CNF Nat} {ports : Names} {t : ScopeTable} (found : inspect base f ports = some t) :
    ∃ table, read (budget base f) base f ports = some table ∧ check ports table.1 table.2 = some t :=
  Option.bind_eq_some_iff.mp found

theorem inspect_exact {base f : CNF Nat} {ports : Names} {t : ScopeTable}
    (found : inspect base f ports = some t) (thin : ProjectedPins.Binary base)
    (wide : ∀ r ∈ f, r.length ≤ 3) (distinct : ports.Nodup)
    {a : Nat → Bool} (baseModel : base.eval a = true) :
    AffineReads t a ↔ ∃ w : Nat → Bool, f.eval w = true ∧ ∀ v ∈ ports, w v = a v := by
  obtain ⟨table,listed,checked⟩ := inspect_data found
  have present : stamp ports a ∈ table.1 := (read_projection listed thin).1.symm ▸
    (ProjectedPins.projection_exact thin ports _).mpr ⟨a,baseModel,rfl⟩
  exact (check_exact checked present).trans (read_positive_iff listed thin wide distinct baseModel)

theorem inspect_iff_affine {base f : CNF Nat} {ports : Names} {table : Phases × Phases}
    (listed : read (budget base f) base f ports = some table)
    (thin : ProjectedPins.Binary base) :
    (inspect base f ports).isSome = true ↔ ∃ sys, Represents ports table.1 table.2 sys := by
  have ⟨projection,_,included⟩ := read_projection listed thin
  have shaped : WellFormed ports table.1 := by
    intro p hp
    obtain ⟨a,_,eq⟩ := (ProjectedPins.projection_exact thin ports p).mp (projection ▸ hp)
    exact ⟨a,eq⟩
  simpa only [inspect,listed,Option.bind_some] using check_iff_representable shaped included

def packet (base triples : CNF Nat) (global block : Names) : Option ScopeTable :=
  inspect base (localRows triples block) (boundary global block)

def build (base triples : CNF Nat) (global : Names) : List (Option ScopeTable) :=
  (regions triples).map (packet base triples global)

def finish (base : CNF Nat) (reports : List (Option ScopeTable)) : Option State :=
  if reports.all Option.isSome then some (board (reports.filterMap id),base.relabel visible) else none

def compile (f : CNF Nat) : Option State :=
  if SourceBackdoor.narrow f then
    let base := binaryRows f
    finish base (build base (ternary f) base.distinctVars)
  else none

theorem compile_spec {f : CNF Nat} {s : State} (found : compile f = some s) :
    (∀ r ∈ f, r.length ≤ 3) ∧
      (build (binaryRows f) (ternary f) (binaryRows f).distinctVars).all Option.isSome = true ∧
      s = (board ((build (binaryRows f) (ternary f) (binaryRows f).distinctVars).filterMap id),
        (binaryRows f).relabel visible) := by
  by_cases wide : SourceBackdoor.narrow f = true
  · simp only [compile,wide,ite_true,finish] at found
    split at found
    · exact ⟨(SourceBackdoor.narrow_iff _).mp wide,by assumption,(Option.some.inj found).symm⟩
    · contradiction
  · simp [compile,wide] at found

theorem compile_exact {f : CNF Nat} {s : State} (found : compile f = some s) :
    Satisfiable s ↔ f.Satisfiable := by
  obtain ⟨wide,ready,rfl⟩ := compile_spec found
  let base := binaryRows f
  let reports := build base (ternary f) base.distinctVars
  let ts := reports.filterMap id
  have thin : ProjectedPins.Binary base := fun _ hr => (mem_binary.mp hr).2
  have laws {b : Names} (hb : b ∈ regions (ternary f)) {t : ScopeTable}
      (computed : packet base (ternary f) base.distinctVars b = some t)
      {a : Nat → Bool} (ha : base.eval a = true) :
      AffineReads t a ↔ ∃ w : Nat → Bool, (localRows (ternary f) b).eval w = true ∧
        ∀ v ∈ boundary base.distinctVars b, w v = a v :=
    inspect_exact computed thin (fun _ hr => (ternary_mem.mp (mem_local.mp hr).1).2.le)
      ((region_unique hb).filter _) ha
  rw [← regional_models_sat f wide]
  change (∃ a : Nat → Bool, (board ts).Holds a ∧ (base.relabel visible).eval a = true) ↔
    ∃ a, RegionalModels f a
  constructor
  · rintro ⟨w,hw,hm⟩
    let a := w ∘ visible
    have hBase : base.eval a = true := by simpa only [CNF.eval_relabel] using hm
    have all := (ScopeAffineSamples.board_exact ts a).mp ⟨w,hw,fun _ => rfl⟩
    refine ⟨a,hBase,?_⟩
    intro b hb
    have listed : packet base (ternary f) base.distinctVars b ∈ reports := List.mem_map_of_mem hb
    have existsPacket := List.all_eq_true.mp ready _ listed
    obtain ⟨t,computed⟩ := Option.isSome_iff_exists.mp existsPacket
    have selected : t ∈ ts := List.mem_filterMap.mpr ⟨_,listed,computed⟩
    exact (laws hb computed hBase).mp (all t selected)
  · rintro ⟨a,hBase,localModels⟩
    have all : ∀ t ∈ ts, AffineReads t a := by
      intro t ht
      obtain ⟨opt,listed,computed⟩ := List.mem_filterMap.mp ht
      obtain ⟨b,hb,same⟩ := List.mem_map.mp listed
      exact (laws hb (same.trans computed) hBase).mpr (localModels b hb)
    obtain ⟨w,model,visibleValues⟩ := (ScopeAffineSamples.board_exact ts a).mpr all
    refine ⟨w,model,?_⟩
    have eq : w ∘ visible = a := funext visibleValues
    rw [CNF.eval_relabel,eq]
    exact hBase

def attempt (rankCap : Nat) (f : CNF Nat) : Option Bool :=
  (compile f).bind (AffineRelativeBasis.solveRank rankCap)

theorem attempt_exact {rankCap : Nat} {f : CNF Nat} {b : Bool} (found : attempt rankCap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨s,compiled,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (AffineRelativeBasis.solveRank_exact answer).trans (compile_exact compiled)

def fromSAT (rankCap cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (Horn.fromSAT cap oldCap f).orElse fun _ => attempt rankCap f

theorem from_sat_exact {rankCap cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (found : fromSAT rankCap cap oldCap f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : Horn.fromSAT cap oldCap f with
  | none => exact attempt_exact (by simpa [fromSAT,prior] using found)
  | some a =>
    have eq : a = b := by simpa [fromSAT,prior] using found
    subst b
    exact Horn.from_sat_exact prior

theorem preserves_answer {rankCap cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (prior : Horn.fromSAT cap oldCap f = some b) : fromSAT rankCap cap oldCap f = some b := by
  simp [fromSAT,prior]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
