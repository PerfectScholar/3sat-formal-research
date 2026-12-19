import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextHornClauses

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)
open PhaseJoin.Cofactor.HornBlock.Orientation

set_option maxHeartbeats 1400000

def inspect (cap : Nat) (base f : CNF Nat) (ports : Names) : Option (CNF Nat) :=
  (read cap base f ports).map fun table => summarize table.1 table.2

theorem inspect_data {cap : Nat} {base f : CNF Nat} {ports : Names} {g : CNF Nat}
    (found : inspect cap base f ports = some g) :
    ∃ table, read cap base f ports = some table ∧ summarize table.1 table.2 = g :=
  Option.map_eq_some_iff.mp found

theorem read_well_formed {cap : Nat} {base f : CNF Nat} {ports : Names} {table : Phases × Phases}
    (listed : read cap base f ports = some table) (thin : ProjectedPins.Binary base) :
    WellFormed ports table.1 := by
  intro p hp
  have data := read_projection listed thin
  obtain ⟨a,_,same⟩ := (ProjectedPins.projection_exact thin ports p).mp (data.1 ▸ hp)
  exact ⟨a,same⟩

theorem inspect_exact {cap : Nat} {base f : CNF Nat} {ports : Names} {g : CNF Nat}
    (found : inspect cap base f ports = some g) (thin : ProjectedPins.Binary base)
    (wide : ∀ r ∈ f, r.length ≤ 3) (distinct : ports.Nodup)
    {a : Nat → Bool} (baseModel : base.eval a = true) :
    g.eval a = true ↔ ∃ w : Nat → Bool, f.eval w = true ∧ ∀ v ∈ ports, w v = a v := by
  obtain ⟨table,listed,rfl⟩ := inspect_data found
  have data := read_projection listed thin
  have shaped := read_well_formed listed thin
  have hp : (ports.map fun v => (v,a v)) ∈ table.1 := data.1.symm ▸
    (ProjectedPins.projection_exact thin ports _).mpr ⟨a,baseModel,rfl⟩
  rw [← accepts_exact (summary_scope shaped) a,summary_exact shaped data.2.2 hp]
  exact read_positive_iff listed thin wide distinct baseModel

theorem inspect_count {cap : Nat} {base f : CNF Nat} {ports : Names} {g : CNF Nat}
    (found : inspect cap base f ports = some g) (thin : ProjectedPins.Binary base) : g.length ≤ cap := by
  obtain ⟨table,listed,rfl⟩ := inspect_data found
  exact (summary_count _ _).trans (read_projection listed thin).2.1

def packet (cap : Nat) (base triples : CNF Nat) (global block : Names) : Option (CNF Nat) :=
  inspect cap base (localRows triples block) (boundary global block)

def build (cap : Nat) (base triples : CNF Nat) (global : Names) : List (Option (CNF Nat)) :=
  (regions triples).map (packet cap base triples global)

def compile (cap : Nat) (f : CNF Nat) : Option (CNF Nat) :=
  if SourceBackdoor.narrow f then
    let base := binaryRows f
    finish base (build cap base (ternary f) base.distinctVars)
  else none

theorem compile_spec {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g) :
    (∀ r ∈ f, r.length ≤ 3) ∧
    (build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars).all Option.isSome = true ∧
    g = assemble (binaryRows f) (build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars) := by
  by_cases wide : SourceBackdoor.narrow f = true
  · simp only [compile,wide,ite_true,finish] at found
    split at found
    · exact ⟨(SourceBackdoor.narrow_iff _).mp wide,by assumption,(Option.some.inj found).symm⟩
    · contradiction
  · simp [compile,wide] at found

theorem compile_exact {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨wide,ready,rfl⟩ := compile_spec found
  refine assemble_packet_exact f wide _ ready ?_
  intro b hb out test a baseModel
  exact inspect_exact test (fun r hr => (mem_binary.mp hr).2)
    (fun r hr => (ternary_mem.mp (mem_local.mp hr).1).2.le) ((region_unique hb).filter _) baseModel

theorem compile_if_reads {cap : Nat} {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3)
    (complete : ∀ b ∈ regions (ternary f),
      ∃ table, read cap (binaryRows f) (localRows (ternary f) b)
        (boundary (binaryRows f).distinctVars b) = some table) : ∃ g, compile cap f = some g := by
  let base := binaryRows f
  have ready : (build cap base (ternary f) base.distinctVars).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro report hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨table,ht⟩ := complete b hb
    simp [packet,inspect,base,ht]
  exact ⟨assemble (binaryRows f) (build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars),
    by simp only [compile,(SourceBackdoor.narrow_iff f).mpr wide,ite_true,finish,show
      (build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars).all Option.isSome = true from ready]⟩

theorem compile_horn_of_common {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g)
    (mask : Nat → Bool) (baseHorn : (PolarityChange.formula mask (binaryRows f)).IsHorn)
    (each : ∀ b ∈ regions (ternary f), ∀ table,
      read cap (binaryRows f) (localRows (ternary f) b) (boundary (binaryRows f).distinctVars b) = some table →
      MeetClosed mask (TableModel (boundary (binaryRows f).distinctVars b) table.2)) :
    (PolarityChange.formula mask g).IsHorn := by
  obtain ⟨_,_,rfl⟩ := compile_spec found
  intro row hr
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp used with base | extra
  · exact baseHorn _ (List.mem_map_of_mem base)
  · obtain ⟨out,report,used⟩ := List.mem_flatten.mp extra
    have listed : some out ∈ build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars := by
      simpa using List.mem_filterMap.mp report
    obtain ⟨b,hb,ready⟩ := List.mem_map.mp listed
    obtain ⟨table,seen,rfl⟩ := inspect_data ready
    have thin : ProjectedPins.Binary (binaryRows f) := fun _ hr => (mem_binary.mp hr).2
    have data := read_projection seen thin
    have horn := summary_horn mask (read_well_formed seen thin) data.2.2
      ((region_unique hb).filter _) (each b hb table seen)
    exact horn _ (List.mem_map_of_mem used)

private theorem renamed_meet {f : CNF Nat} {mask : Nat → Bool}
    (horn : (PolarityChange.formula mask f).IsHorn) {a b : Nat → Bool}
    (ha : f.eval a = true) (hb : f.eval b = true) :
    f.eval (PolarityChange.assignment mask (fun v =>
      PolarityChange.assignment mask a v && PolarityChange.assignment mask b v)) = true := by
  let g := PolarityChange.formula mask f
  have modelA : g.eval (PolarityChange.assignment mask a) = true := by
    change (PolarityChange.formula mask f).eval (PolarityChange.assignment mask a) = true
    rw [PolarityChange.formula_eval,PolarityChange.assignment_inverse]
    exact ha
  have modelB : g.eval (PolarityChange.assignment mask b) = true := by
    change (PolarityChange.formula mask f).eval (PolarityChange.assignment mask b) = true
    rw [PolarityChange.formula_eval,PolarityChange.assignment_inverse]
    exact hb
  exact (PolarityChange.formula_eval mask _ f).symm.trans
    ((isPolymorphism_and_iff _).mp (CNF.isPolymorphism_and horn) _ modelA _ modelB)

theorem summary_closed_of_horn {base : CNF Nat} {ports : Names} {phases positive : Phases}
    (thin : ProjectedPins.Binary base) (listed : phases = ProjectedPins.projection base ports)
    (included : positive ⊆ phases) (mask : Nat → Bool)
    (baseHorn : (PolarityChange.formula mask base).IsHorn)
    (summaryHorn : (PolarityChange.formula mask (summarize phases positive)).IsHorn) :
    MeetClosed mask (TableModel ports positive) := by
  let g := summarize phases positive
  have shaped : WellFormed ports phases := by
    intro p hp
    obtain ⟨a,_,eq⟩ := (ProjectedPins.projection_exact thin ports p).mp (listed ▸ hp)
    exact ⟨a,eq⟩
  have liftModel (a : Nat → Bool) (wanted : TableModel ports positive (PolarityChange.assignment mask a)) :
      ∃ w : Nat → Bool, base.eval w = true ∧ g.eval w = true ∧
        ∀ v ∈ ports, PolarityChange.assignment mask w v = a v := by
    have allowed := included wanted
    obtain ⟨w,wb,eq⟩ := (ProjectedPins.projection_exact thin ports _).mp (listed ▸ allowed)
    have matchW : (ports.map fun v => (v,w v)) ∈ positive := eq ▸ wanted
    have wg : g.eval w = true := (accepts_exact (summary_scope shaped) w).symm.trans
      ((summary_exact shaped included (included matchW)).mpr matchW)
    refine ⟨w,wb,wg,?_⟩
    intro v inside
    have used := List.mem_map_of_mem (f := fun u => (u,w u)) inside
    rw [← eq] at used
    obtain ⟨u,_,same⟩ := List.mem_map.mp used
    have sameName : u = v := congrArg Prod.fst same
    subst u
    have sameBit : PolarityChange.assignment mask a v = w v := congrArg Prod.snd same
    calc
      PolarityChange.assignment mask w v = PolarityChange.assignment mask (PolarityChange.assignment mask a) v :=
        congrArg (fun bit => SignedPropagationSubstitution.signedValue bit (mask v)) sameBit.symm
      _ = a v := congrFun (PolarityChange.assignment_inverse mask a) v
  intro a b ha hb
  obtain ⟨w,wb,wg,aw⟩ := liftModel a ha
  obtain ⟨z,zb,zg,bz⟩ := liftModel b hb
  let c := PolarityChange.assignment mask (fun v =>
    PolarityChange.assignment mask w v && PolarityChange.assignment mask z v)
  have cBase : base.eval c = true := renamed_meet baseHorn wb zb
  have cSummary : g.eval c = true := renamed_meet summaryHorn wg zg
  have allowed := (ProjectedPins.projection_exact thin ports _).mpr ⟨c,cBase,rfl⟩
  have fits := (accepts_exact (summary_scope shaped) c).trans cSummary
  have yes := (summary_exact shaped included (listed.symm ▸ allowed)).mp fits
  have eq : (ports.map fun v => (v,c v)) =
      ports.map (fun v => (v,PolarityChange.assignment mask (fun u => a u && b u) v)) := by
    apply List.map_congr_left
    intro v hv
    have first := aw v hv
    have second := bz v hv
    change (v,PolarityChange.assignment mask (fun v =>
      PolarityChange.assignment mask w v && PolarityChange.assignment mask z v) v) = _
    unfold PolarityChange.assignment
    change (v,SignedPropagationSubstitution.signedValue
      (PolarityChange.assignment mask w v && PolarityChange.assignment mask z v) (mask v)) = _
    rw [first,second]
  change (ports.map fun v => (v,PolarityChange.assignment mask (fun u => a u && b u) v)) ∈ positive
  exact eq ▸ yes

theorem compile_horn_iff_common {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g)
    (mask : Nat → Bool) : (PolarityChange.formula mask g).IsHorn ↔
    (PolarityChange.formula mask (binaryRows f)).IsHorn ∧
    ∀ b ∈ regions (ternary f), ∀ table,
      read cap (binaryRows f) (localRows (ternary f) b) (boundary (binaryRows f).distinctVars b) = some table →
      MeetClosed mask (TableModel (boundary (binaryRows f).distinctVars b) table.2) := by
  refine ⟨?_,fun ⟨base,each⟩ => compile_horn_of_common found mask base each⟩
  obtain ⟨_,_,rfl⟩ := compile_spec found
  intro horn
  let base := binaryRows f
  let out := build cap base (ternary f) base.distinctVars
  have inherit {p : CNF Nat} (sub : p ⊆ assemble base out) : (PolarityChange.formula mask p).IsHorn := by
    intro r hr
    obtain ⟨old,live,rfl⟩ := List.mem_map.mp hr
    exact horn _ (List.mem_map_of_mem (sub live))
  have baseHorn : (PolarityChange.formula mask base).IsHorn :=
    inherit (fun _ hr => List.mem_append_left _ hr)
  refine ⟨baseHorn,?_⟩
  intro b hb table listed
  let part := summarize table.1 table.2
  have report : packet cap base (ternary f) base.distinctVars b = some part := by
    simp [packet,inspect,base,part,listed]
  have used : some part ∈ out := report ▸ List.mem_map_of_mem hb
  have partIn : part ∈ out.filterMap id := List.mem_filterMap.mpr ⟨some part,used,rfl⟩
  have partHorn : (PolarityChange.formula mask part).IsHorn := inherit fun r hr =>
    List.mem_append_right _ (List.mem_flatten.mpr ⟨part,partIn,hr⟩)
  have thin : ProjectedPins.Binary base := fun r hr => (mem_binary.mp hr).2
  have data := read_projection listed thin
  exact summary_closed_of_horn thin data.1 data.2.2 mask baseHorn partHorn

def attempt (cap : Nat) (f : CNF Nat) : Option Bool :=
  (compile cap f).bind decideHorn

theorem attempt_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : attempt cap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,compiled,answer⟩ := Option.bind_eq_some_iff.mp found
  exact ((decideHorn_spec g b).mp answer).2.trans (compile_exact compiled)

theorem attempt_of_common {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g)
    (mask : Nat → Bool) (baseHorn : (PolarityChange.formula mask (binaryRows f)).IsHorn)
    (each : ∀ b ∈ regions (ternary f), ∀ table,
      read cap (binaryRows f) (localRows (ternary f) b) (boundary (binaryRows f).distinctVars b) = some table →
      MeetClosed mask (TableModel (boundary (binaryRows f).distinctVars b) table.2)) :
    ∃ b, attempt cap f = some b := by
  have maskWorks := compile_horn_of_common found mask baseHorn each
  have succeeds := (solve_checks g).mpr ⟨mask,maskWorks⟩
  exact ⟨HornSAT.solve (PhaseJoin.Cofactor.HornBlock.Orientation.oriented g),
    by simp [attempt,found,decideHorn,succeeds]⟩

def fromSAT (cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (Context.fromSAT cap oldCap f).orElse fun _ => attempt cap f

theorem from_sat_exact {cap oldCap : Nat} {f : CNF Nat} {b : Bool} (found : fromSAT cap oldCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases prior : Context.fromSAT cap oldCap f with
  | none => exact attempt_exact (by simpa [fromSAT,prior] using found)
  | some a =>
    have eq : a = b := by simpa [fromSAT,prior] using found
    subst b
    exact Context.from_sat_exact prior

theorem preserves_answer {cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (prior : Context.fromSAT cap oldCap f = some b) : fromSAT cap oldCap f = some b := by
  simp [fromSAT,prior]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn
