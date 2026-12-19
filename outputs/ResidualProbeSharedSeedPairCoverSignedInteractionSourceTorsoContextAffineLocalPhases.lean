import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalCuts

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1700000

abbrev Replies := List (Pins × Option Bool)

def project (s : Mixed) (ports : Names) : Mixed := AffineAbsorption.project (s,ports)

def prepare (s : Mixed) (ports : Names) : Option Mixed :=
  let core := project s ports
  let known := AffineFrameConsequences.hull s.2
  if XORSAT.solve (core.1 ++ known) then
    some (AffineRelativeBasis.select known core.1,core.2)
  else none

def phase (rankCap : Nat) (saved : Option Mixed) (pins : Pins) : Option Bool :=
  saved.elim (some false) fun s => AffineRelativeBasis.solveBudget rankCap (s.1,s.2 ++ ProjectedPins.units pins)

def replies (rankCap : Nat) (saved : Option Mixed) (phases : Phases) : Replies :=
  phases.map fun pins => (pins,phase rankCap saved pins)

def positives (answered : Replies) : Phases :=
  (answered.filter fun r => r.2 == some true).map Prod.fst

def finishPacket (ports : Names) (phases : Phases) (answers : Replies) : Option (CNF Nat) :=
  if answers.all (fun r => r.2.isSome) then Context.summarize ports phases (positives answers) else none

def inspect (rankCap phaseCap : Nat) (base : CNF Nat) (s : Mixed) (ports : Names) : Option (CNF Nat) :=
  (ProjectedPins.run (base,phaseCap) ports).bind fun phases =>
    finishPacket ports phases (replies rankCap (prepare s ports) phases)

theorem project_pin_exact (s : Mixed) (ports : Names) (pins : Pins)
    (within : ∀ l ∈ pins, l.1 ∈ ports) :
    Satisfiable ((project s ports).1,(project s ports).2 ++ ProjectedPins.units pins) ↔
      ∃ a : Nat → Bool, s.1.Holds a ∧ s.2.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
  let hidden := AffineAbsorption.hidden (s,ports)
  constructor
  · rintro ⟨a,core,body⟩
    obtain ⟨w,agrees,original⟩ := (PhaseJoin.AffineRows.project_exact s.1 hidden a).mp core
    obtain ⟨rows,values⟩ := Bool.and_eq_true_iff.mp
      (show (s.2.eval a && (ProjectedPins.units pins).eval a) = true by
        simpa only [project,AffineAbsorption.project,CNF.eval_append] using body)
    have rows' : s.2.eval w = true := (CNF.eval_congr (fun v hv => agrees v (by
      simp [hidden,AffineAbsorption.hidden,hv]))).trans rows
    refine ⟨w,original,rows',?_⟩
    intro l hl
    have held := (ProjectedPins.units_exact pins a).mp values l hl
    exact (agrees l.1 (by simp [hidden,AffineAbsorption.hidden,within l hl])).trans held
  · rintro ⟨a,model,rows,values⟩
    refine ⟨a,(PhaseJoin.AffineRows.project_exact s.1 hidden a).mpr ⟨a,fun _ _ => rfl,model⟩,?_⟩
    have units := (ProjectedPins.units_exact pins a).mpr values
    simp only [project,AffineAbsorption.project,CNF.eval_append,rows,units,Bool.true_and]

theorem phase_exact {s : Mixed} {ports : Names} {pins : Pins} {rankCap : Nat} {b : Bool}
    (thin : ProjectedPins.Binary s.2) (within : ∀ l ∈ pins, l.1 ∈ ports)
    (found : phase rankCap (prepare s ports) pins = some b) :
    b = true ↔ ∃ a : Nat → Bool, s.1.Holds a ∧ s.2.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
  let core := project s ports
  let known := AffineFrameConsequences.hull s.2
  have context {a : Nat → Bool} (holds : (core.2 ++ ProjectedPins.units pins).eval a = true) :
      known.Holds a :=
    AffineFrameConsequences.hull_holds thin (Bool.and_eq_true_iff.mp
      (show (s.2.eval a && (ProjectedPins.units pins).eval a) = true by
        simpa only [core,project,AffineAbsorption.project,CNF.eval_append] using holds)).1
  by_cases live : XORSAT.solve (core.1 ++ known) = true
  · have answer : AffineRelativeBasis.solveBudget rankCap
        (AffineRelativeBasis.select known core.1,core.2 ++ ProjectedPins.units pins) = some b := by
      simpa only [phase,prepare,show XORSAT.solve ((project s ports).1 ++ AffineFrameConsequences.hull s.2)
        = true from live,ite_true,Option.elim_some] using found
    rw [AffineRelativeBasis.solveBudget_exact answer,← project_pin_exact s ports pins within]
    exact exists_congr fun a => ⟨fun ⟨basis,formula⟩ =>
      ⟨(AffineRelativeBasis.select_exact known core.1 a (context formula)).mp basis,formula⟩,
      fun ⟨all,formula⟩ =>
      ⟨(AffineRelativeBasis.select_exact known core.1 a (context formula)).mpr all,formula⟩⟩
  · have eq : false = b := by
      simpa only [phase,prepare,ite_eq_right (show XORSAT.solve
        ((project s ports).1 ++ AffineFrameConsequences.hull s.2) ≠ true from live),
        Option.elim_none,Option.some.injEq] using found
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    intro sat
    obtain ⟨a,holds,formula⟩ := (project_pin_exact s ports pins within).mpr sat
    exact live ((XORSAT.solve_eq_true_iff _).mpr
      ⟨a,(AffineRelativeBasis.holds_append _ _ _).mpr ⟨holds,context formula⟩⟩)

theorem positives_subset (rankCap : Nat) (saved : Option Mixed) (phases : Phases) :
    positives (replies rankCap saved phases) ⊆ phases := by
  intro pins hp
  obtain ⟨r,hr,same⟩ := List.mem_map.mp hp
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  exact same ▸ hp

theorem positives_iff {rankCap : Nat} {saved : Option Mixed} {phases : Phases} {p : Pins} (present : p ∈ phases) :
    p ∈ positives (replies rankCap saved phases) ↔ phase rankCap saved p = some true := by
  constructor
  · intro listed
    obtain ⟨r,hr,same⟩ := List.mem_map.mp listed
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    exact same ▸ (beq_iff_eq.mp (List.mem_filter.mp hr).2)
  · intro yes
    exact List.mem_map.mpr ⟨(p,phase rankCap saved p),
      List.mem_filter.mpr ⟨List.mem_map_of_mem present,beq_iff_eq.mpr yes⟩,rfl⟩

theorem inspect_data {rankCap phaseCap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names} {g : CNF Nat}
    (found : inspect rankCap phaseCap base s ports = some g) :
    ∃ phases, ProjectedPins.run (base,phaseCap) ports = some phases ∧
      (replies rankCap (prepare s ports) phases).all (fun r => r.2.isSome) = true ∧
      Context.summarize ports phases (positives (replies rankCap (prepare s ports) phases)) = some g := by
  obtain ⟨phases,listed,done⟩ := Option.bind_eq_some_iff.mp found
  simp only [finishPacket] at done
  split at done
  · exact ⟨phases,listed,by assumption,done⟩
  · contradiction

theorem inspect_width {rankCap phaseCap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names} {g : CNF Nat}
    (found : inspect rankCap phaseCap base s ports = some g) : ∀ r ∈ g, r.length ≤ 2 := by
  obtain ⟨_,_,_,done⟩ := inspect_data found
  obtain ⟨rfl,_⟩ := Context.summarize_output done
  exact fun r hr => (Context.hull_shape _ _ r hr).1

theorem inspect_exact {rankCap phaseCap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names} {g : CNF Nat}
    (found : inspect rankCap phaseCap base s ports = some g)
    (thin : ProjectedPins.Binary base) (localThin : ProjectedPins.Binary s.2)
    {a : Nat → Bool} (model : base.eval a = true) :
    g.eval a = true ↔ Extends s ports a := by
  obtain ⟨phases,listed,answered,done⟩ := inspect_data found
  let p := stamp ports a
  let saved := prepare s ports
  have present : p ∈ phases := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin ports p).mpr ⟨a,model,rfl⟩
  have tested : (p,phase rankCap saved p) ∈ replies rankCap saved phases := List.mem_map_of_mem present
  have complete : (phase rankCap saved p).isSome = true := List.all_eq_true.mp answered _ tested
  obtain ⟨answer,got⟩ := Option.isSome_iff_exists.mp complete
  obtain ⟨eq,exactOn⟩ := Context.summarize_output done
  have names : ∀ r ∈ g, ∀ l ∈ r, l.1 ∈ ports :=
    fun r hr => (Context.hull_shape ports _ r (eq ▸ hr)).2
  have within : ∀ l ∈ p, l.1 ∈ ports := by simp [p,stamp]
  rw [← Context.accepts_exact names a]
  change Context.accepts g p = true ↔ Extends s ports a
  rw [exactOn p present,positives_iff present,got,Option.some.injEq,
    phase_exact localThin within got]
  simp [Extends,p,stamp]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
