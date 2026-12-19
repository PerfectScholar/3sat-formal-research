import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRank

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1500000

abbrev Report := Names × Phases × Phases
abbrev Batch := CNF Nat × List Report

def observe (rankCap phaseCap : Nat) (base : CNF Nat) (s : Mixed) (ports : Names) : Option Report :=
  (ProjectedPins.run (base,phaseCap) ports).bind fun phases =>
    let seen := replies rankCap (prepare s ports) phases
    if seen.all (fun r => r.2.isSome) then some (ports,phases,positives seen) else none

def observeSite (rankCap phaseCap : Nat) (s : Mixed) (base : CNF Nat) (ns b : Names) : Option Report :=
  observe rankCap phaseCap base (piece s b) (boundary ns b)

def gather (rankCap phaseCap : Nat) (s : Mixed) (out : Layout) : List (Option Report) :=
  out.1.map (observeSite rankCap phaseCap s out.2 out.2.distinctVars)

def finish (base : CNF Nat) (reports : List (Option Report)) : Option Batch :=
  if reports.all Option.isSome then some (base,reports.filterMap id) else none

def collect (rankCap phaseCap : Nat) (s : Mixed) : Option Batch :=
  if s.2.all AffineBinaryAbsorption.binary then
    if XORSAT.solve s.1 then
      let out := layout s
      finish out.2 (gather rankCap phaseCap s out)
    else some ([[]],[])
  else none

def Model (batch : Batch) (a : Nat → Bool) : Prop :=
  batch.1.eval a = true ∧ ∀ r ∈ batch.2, stamp r.1 a ∈ r.2.2

def Ready (batch : Batch) : Prop := ProjectedPins.Binary batch.1 ∧
  ∀ r ∈ batch.2, (∀ pins, pins ∈ r.2.1 ↔ pins ∈ ProjectedPins.projection batch.1 r.1) ∧ r.2.2 ⊆ r.2.1

theorem observe_data {k cap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names} {t : Report}
    (found : observe k cap base s ports = some t) :
    t.1 = ports ∧ ProjectedPins.run (base,cap) ports = some t.2.1 ∧
      (replies k (prepare s ports) t.2.1).all (fun r => r.2.isSome) = true ∧
      t.2.2 = positives (replies k (prepare s ports) t.2.1) := by
  obtain ⟨phases,listed,checked⟩ := Option.bind_eq_some_iff.mp found
  simp only at checked
  split at checked
  · obtain rfl := Option.some.inj checked
    exact ⟨rfl,listed,by assumption,rfl⟩
  · contradiction

theorem observe_ready {k cap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names} {t : Report}
    (found : observe k cap base s ports = some t) (thin : ProjectedPins.Binary base) :
    t.2.1 = ProjectedPins.projection base t.1 ∧ t.2.2 ⊆ t.2.1 := by
  obtain ⟨eq,listed,_,pos⟩ := observe_data found
  exact ⟨eq.symm ▸ (ProjectedPins.run_some thin listed).1,
    pos.symm ▸ positives_subset k (prepare s ports) t.2.1⟩

theorem observe_exact {k cap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names} {t : Report}
    (found : observe k cap base s ports = some t) (thin : ProjectedPins.Binary base)
    (localThin : ProjectedPins.Binary s.2) {a : Nat → Bool} (ha : base.eval a = true) :
    stamp t.1 a ∈ t.2.2 ↔ Extends s ports a := by
  obtain ⟨eq,listed,complete,pos⟩ := observe_data found
  let pins := stamp ports a
  have hp : pins ∈ t.2.1 := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin ports pins).mpr ⟨a,ha,rfl⟩
  have h : (pins,phase k (prepare s ports) pins) ∈ replies k (prepare s ports) t.2.1 := List.mem_map_of_mem hp
  have decided : (phase k (prepare s ports) pins).isSome = true := List.all_eq_true.mp complete _ h
  obtain ⟨b,result⟩ := Option.isSome_iff_exists.mp decided
  have belongs : ∀ l ∈ pins, l.1 ∈ ports := by simp [pins,stamp]
  rw [eq,pos,positives_iff hp,result,Option.some.injEq,phase_exact localThin belongs result]
  simp [pins,stamp,Extends]

theorem binary_from_observe (k cap : Nat) (base : CNF Nat) (s : Mixed) (ports : Names) :
    inspect k cap base s ports =
      (observe k cap base s ports).bind (fun t => Context.summarize t.1 t.2.1 t.2.2) := by
  cases h : ProjectedPins.run (base,cap) ports with
  | none => simp [inspect,observe,h]
  | some phases =>
    by_cases ready : (replies k (prepare s ports) phases).all (fun r => r.2.isSome) = true <;>
      simp [inspect,observe,h,finishPacket,ready]

private theorem finish_data {base : CNF Nat} {reports : List (Option Report)} {batch : Batch}
    (found : finish base reports = some batch) :
    reports.all Option.isSome = true ∧ batch = (base,reports.filterMap id) := by
  unfold finish at found
  split at found
  · exact ⟨by assumption,(Option.some.inj found).symm⟩
  · contradiction

theorem finish_ready {k cap : Nat} {s : Mixed} {batch : Batch} (thin : ProjectedPins.Binary s.2)
    (found : finish (layout s).2 (gather k cap s (layout s)) = some batch) : Ready batch := by
  obtain ⟨_,rfl⟩ := finish_data found
  have base := cross_width thin
  refine ⟨base,?_⟩
  intro t ht
  obtain ⟨opt,listed,picked⟩ := List.mem_filterMap.mp ht
  obtain ⟨b,_,eq⟩ := List.mem_map.mp listed
  obtain ⟨same,subset⟩ := observe_ready (eq.trans picked) base
  exact ⟨fun pins => by rw [same],subset⟩

theorem finish_exact {k cap : Nat} {s : Mixed} {batch : Batch} (thin : ProjectedPins.Binary s.2)
    (live : XORSAT.Satisfiable s.1)
    (found : finish (layout s).2 (gather k cap s (layout s)) = some batch) :
    (∃ a, Model batch a) ↔ Satisfiable s := by
  obtain ⟨all,rfl⟩ := finish_data found
  let out := layout s
  let reports := gather k cap s out
  rw [← regional_sat s live]
  apply exists_congr fun a => ?_
  have law {b : Names} {t : Report}
      (wrote : observeSite k cap s out.2 out.2.distinctVars b = some t) (base : out.2.eval a = true) :
      stamp t.1 a ∈ t.2.2 ↔ Extends (piece s b) (boundary out.2.distinctVars b) a :=
    observe_exact wrote (cross_width thin) (piece_width thin b) base
  constructor
  · rintro ⟨base,accepted⟩
    refine ⟨base,?_⟩
    intro b hb
    have there : observeSite k cap s out.2 out.2.distinctVars b ∈ reports := List.mem_map_of_mem hb
    obtain ⟨t,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ there)
    exact (law wrote base).mp (accepted t (List.mem_filterMap.mpr ⟨_,there,wrote⟩))
  · rintro ⟨base,locals⟩
    refine ⟨base,?_⟩
    intro t ht
    obtain ⟨opt,listed,chosen⟩ := List.mem_filterMap.mp ht
    obtain ⟨b,hb,wrote⟩ := List.mem_map.mp listed
    exact (law (wrote.trans chosen) base).mpr (locals b hb)

private theorem empty_batch_ready : Ready (([[]] : CNF Nat),[]) := by
  simp [Ready,ProjectedPins.Binary]

theorem collect_spec {k cap : Nat} {s : Mixed} {batch : Batch}
    (found : collect k cap s = some batch) : Ready batch ∧ ((∃ a, Model batch a) ↔ Satisfiable s) := by
  by_cases narrow : s.2.all AffineBinaryAbsorption.binary = true
  · have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr)
    by_cases live : XORSAT.solve s.1 = true
    · have completed : finish (layout s).2 (gather k cap s (layout s)) = some batch := by
        simpa only [collect,narrow,live,ite_true] using found
      exact ⟨finish_ready thin completed,finish_exact thin ((XORSAT.solve_eq_true_iff _).mp live) completed⟩
    · have eq : (([[]] : CNF Nat),[]) = batch := Option.some.inj
        (by simpa only [collect,narrow,ite_true,ite_eq_right live] using found)
      subst batch
      have no : ¬ Satisfiable s := fun ⟨a,h,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,h⟩)
      exact ⟨empty_batch_ready,by simp [Model,CNF.eval_cons,no]⟩
  · simp [collect,narrow] at found

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
