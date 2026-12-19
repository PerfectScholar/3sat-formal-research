import ResidualAffineSignalExteriorPeel

/-! Use the remaining 2-CNF as a feasibility filter for the exterior
projection. Keep one binary veto per rejected feasible profile, so the
size of the emitted summary depends on the profile cap. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative

open Cslib Cslib.Logic.PL Cslib.Complexity
open FreeProjection (Formula)
open TwoTerminal (Names outsideRows mem_outside mem_local)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases rowYes accepts hull summarize summarize_output hull_shape accepts_exact Determines)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites prepare phase replies positives positives_iff phase_exact inspect_of_binary_keys Extends)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState)

set_option maxRecDepth 6200
set_option maxHeartbeats 2200000

def veto (p : CNF Nat × Pins) : Option (Clause Nat) := p.1.find? fun r => !rowYes p.2 r

def vetoes (p : Names × Phases × Phases) : List (Option (Clause Nat)) :=
  let shared := hull p.1 p.2.2
  (p.2.1.filter fun row => !p.2.2.contains row).map fun row => veto (shared,row)

def compact (p : Names × Phases × Phases) : Option (CNF Nat) :=
  let choices := vetoes p
  if choices.all Option.isSome then some (choices.filterMap id) else none

private theorem compact_data {ports : Names} {phases positive : Phases} {g : CNF Nat}
    (done : compact (ports,phases,positive) = some g) :
    (vetoes (ports,phases,positive)).all Option.isSome = true ∧
      g = (vetoes (ports,phases,positive)).filterMap id := by
  dsimp only [compact] at done
  split at done
  · exact ⟨by assumption,(Option.some.inj done).symm⟩
  · contradiction

theorem compact_shape {ports : Names} {phases positive : Phases} {g : CNF Nat}
    (done : compact (ports,phases,positive) = some g) :
    g.length ≤ phases.length ∧ ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ports := by
  obtain ⟨_,rfl⟩ := compact_data done
  constructor
  · have bound := List.length_filterMap_le id (vetoes (ports,phases,positive))
    simp only [vetoes,List.length_map] at bound
    exact bound.trans (List.length_filter_le ..)
  · intro r used
    obtain ⟨choice,member,found⟩ := List.mem_filterMap.mp used
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp member
    exact hull_shape ports positive r (List.mem_of_find?_eq_some found)

theorem compact_exact {ports : Names} {phases positive : Phases} {g : CNF Nat}
    (done : compact (ports,phases,positive) = some g) {p : Pins} (hp : p ∈ phases) :
    accepts g p = true ↔ p ∈ positive := by
  obtain ⟨all,rfl⟩ := compact_data done
  constructor
  · intro acceptsP
    by_contra absent
    have picked : veto (hull ports positive,p) ∈ vetoes (ports,phases,positive) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,by simpa using absent⟩)
    obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ picked)
    have used : r ∈ (vetoes (ports,phases,positive)).filterMap id :=
      List.mem_filterMap.mpr ⟨_,picked,found⟩
    have yes := List.all_eq_true.mp acceptsP _ used
    have no := List.find?_some (p := fun r => !rowYes p r) found
    simp [yes] at no
  · intro present
    apply List.all_eq_true.mpr
    intro r used
    obtain ⟨choice,member,eq⟩ := List.mem_filterMap.mp used
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp member
    have inside : r ∈ hull ports positive := List.mem_of_find?_eq_some eq
    exact List.all_eq_true.mp (List.mem_filter.mp inside).2 p present

theorem compact_iff {ports : Names} {phases positive : Phases} (included : positive ⊆ phases) :
    (compact (ports,phases,positive)).isSome = true ↔
      ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ports) ∧
        ∀ p ∈ phases,accepts g p = true ↔ p ∈ positive := by
  constructor
  · intro hit
    obtain ⟨g,done⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨g,(compact_shape done).2,fun _ hp => compact_exact done hp⟩
  · intro h
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp
      ((CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.summarize_iff included).mpr h)
    obtain ⟨same,onPhases⟩ := summarize_output hit
    have all : (vetoes (ports,phases,positive)).all Option.isSome = true := by
      apply List.all_eq_true.mpr
      intro choice hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
      have rejected : p ∉ positive := by simpa using (List.mem_filter.mp hp).2
      by_cases forced : veto (hull ports positive,p) = none
      · exfalso
        apply rejected
        apply (onPhases p (List.mem_filter.mp hp).1).mp
        rw [same]
        apply List.all_eq_true.mpr
        intro r hr
        have notNo := List.find?_eq_none.mp forced r hr
        cases hr' : rowYes p r
        · simp [hr'] at notNo
        · rfl
      · exact Option.isSome_iff_ne_none.mpr forced
    simp [compact,all]

theorem compact_summarize_iff {ports : Names} {phases positive : Phases} (included : positive ⊆ phases) :
    (compact (ports,phases,positive)).isSome = true ↔ (summarize ports phases positive).isSome = true :=
  (compact_iff included).trans (CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.summarize_iff included).symm

def fromPhases (k : Nat) (q : State × Names × Phases) : Option (CNF Nat) :=
  let answered := replies k (prepare q.1 q.2.1) q.2.2
  if answered.all (fun r => r.2.isSome) then compact (q.2.1,q.2.2,positives answered) else none

def inspect (k : Nat) (base : CNF Nat) (localQuery : State) (names : Names) : Option (CNF Nat) :=
  (ProjectedPins.run (base,4) names).bind fun phases => fromPhases k (localQuery,names,phases)

theorem inspect_iff (k : Nat) (base : CNF Nat) (localQuery : State) (names : Names) :
    (inspect k base localQuery names).isSome = true ↔
      (CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.inspect
        k 4 base localQuery names).isSome = true := by
  cases run : ProjectedPins.run (base,4) names with
  | none =>
    simp [inspect,CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.inspect,run]
  | some phases =>
    let answers := replies k (prepare localQuery names) phases
    have subset : positives answers ⊆ phases :=
      CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.positives_subset _ _ _
    simp only [inspect,CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.inspect,
      run,Option.bind_some,fromPhases,CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.finishPacket]
    change (if answers.all (fun r => r.2.isSome) then compact (names,phases,positives answers) else none).isSome = true ↔
      (if answers.all (fun r => r.2.isSome) then summarize names phases (positives answers) else none).isSome = true
    split
    · exact compact_summarize_iff subset
    · rfl

private theorem inspect_data {k : Nat} {base : CNF Nat} {localQuery : State} {names : Names} {g : CNF Nat}
    (hit : inspect k base localQuery names = some g) :
    ∃ phases,ProjectedPins.run (base,4) names = some phases ∧
      (replies k (prepare localQuery names) phases).all (fun r => r.2.isSome) = true ∧
      compact (names,phases,positives (replies k (prepare localQuery names) phases)) = some g := by
  obtain ⟨phases,listed,done⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only [fromPhases] at done
  split at done
  · exact ⟨phases,listed,by assumption,done⟩
  · contradiction

theorem inspect_shape {k : Nat} {base : CNF Nat} {localQuery : State} {names : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary base) (hit : inspect k base localQuery names = some g) :
    g.length ≤ 4 ∧ ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ names := by
  obtain ⟨phases,listed,_,done⟩ := inspect_data hit
  obtain ⟨count,shape⟩ := compact_shape done
  exact ⟨count.trans (ProjectedPins.run_some thin listed).2,shape⟩

theorem inspect_exact {k : Nat} {base : CNF Nat} {localQuery : State} {names : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary base) (localThin : ProjectedPins.Binary localQuery.2)
    (hit : inspect k base localQuery names = some g) {a : Nat → Bool} (valid : base.eval a = true) :
    g.eval a = true ↔ Extends localQuery names a := by
  obtain ⟨phases,listed,answered,done⟩ := inspect_data hit
  let p := names.map fun v => (v,a v)
  have present : p ∈ phases := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin names p).mpr ⟨a,valid,rfl⟩
  let saved := prepare localQuery names
  have test : (p,phase k saved p) ∈ replies k saved phases := List.mem_map_of_mem present
  obtain ⟨b,reply⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp answered _ test)
  change phase k saved p = some b at reply
  have inScope : ∀ l ∈ p,l.1 ∈ names := by simp [p]
  have acceptsAs : accepts g p = g.eval a :=
    accepts_exact (fun r hr => ((compact_shape done).2 r hr).2) a
  rw [← acceptsAs,compact_exact done present,positives_iff present,reply,Option.some.injEq,
    phase_exact localThin inScope reply]
  simp [Extends,p]

theorem inspect_from_keys {k : Nat} {base : CNF Nat} {q : State} {ports keys : Names}
    (thin : ProjectedPins.Binary base) (localThin : ProjectedPins.Binary q.2) (fits : q.1.length ≤ k)
    (inside : keys ⊆ ports) (small : keys.length ≤ 2) (determines : Determines base ports keys) :
    ∃ g,inspect k base q ports = some g := by
  obtain ⟨_,done⟩ := inspect_of_binary_keys (cap := 4) thin localThin fits (by decide) inside small determines
  apply Option.isSome_iff_exists.mp
  exact (inspect_iff k base q ports).mpr (by simp [done])

def offer (k : Nat) (s : State) (b : Names) : Option Packet :=
  let q := localState s b
  if q.1.isEmpty then none else
    (inspect k (outsideRows s.2 b) q (ports s b)).map (b,·)

def select (k : Nat) (s : State) : Option Packet :=
  if fits s.2 then (sites s.1).findSome? (offer k s) else none
def step (k : Nat) (s : State) : State := (select k s).elim s (replace s)
def close (k : Nat) (s : State) : State := (step k)^[s.1.length] s
def solve (k : Nat) (s : State) : Option Bool := if fits s.2 then finish (close k s) else none
def solveSignals (k : Nat) (f : Formula) : Option Bool := solve k (compile f)

theorem select_thin {k : Nat} {s : State} {p : Packet} (hit : select k s = some p) :
    ProjectedPins.Binary s.2 := by
  unfold select at hit
  split at hit
  · rename_i okay
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp okay r hr)
  · contradiction

theorem select_data {k : Nat} {s : State} {p : Packet} (hit : select k s = some p) :
    ∃ b ∈ sites s.1,∃ g,p = (b,g) ∧ (localState s b).1 ≠ [] ∧
      inspect k (outsideRows s.2 b) (localState s b) (ports s b) = some g := by
  have fit : fits s.2 = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (select_thin hit r hr)
  obtain ⟨b,used,good⟩ := List.exists_of_findSome?_eq_some
    (show (sites s.1).findSome? (offer k s) = some p by simpa only [select,fit,ite_true] using hit)
  dsimp only [offer] at good
  split at good
  · contradiction
  · rename_i nonempty
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp good
    exact ⟨b,used,g,rfl,fun empty => nonempty (by simp [empty]),hg⟩

theorem replacement_shape {k : Nat} {s : State} {b : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary s.2)
    (hit : inspect k (outsideRows s.2 b) (localState s b) (ports s b) = some g) :
    g.length ≤ 4 ∧ ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ports s b :=
  inspect_shape (fun r hr => thin r (mem_outside.mp hr).1) hit

theorem step_sat (k : Nat) {s : State} (thin : ProjectedPins.Binary s.2) :
    Satisfiable (step k s) ↔ Satisfiable s := by
  cases found : select k s with
  | none => simp [step,found]
  | some p =>
    obtain ⟨b,site,g,rfl,_,hit⟩ := select_data found
    have scope (a) := replace_project_of_summary site (fun _ model =>
      inspect_exact (fun r hr => thin r (mem_outside.mp hr).1)
        (fun r hr => thin r (mem_local.mp hr).1) hit model) a
    rw [step,found,Option.elim_some]
    exact ⟨fun ⟨a,model⟩ => let ⟨w,_,hw⟩ := (scope a).mp model; ⟨w,hw⟩,
      fun ⟨a,model⟩ => ⟨a,(scope a).mpr ⟨a,fun _ _ => rfl,model⟩⟩⟩

theorem step_width (k : Nat) {s : State} (thin : ProjectedPins.Binary s.2) :
    ProjectedPins.Binary (step k s).2 := by
  cases found : select k s with
  | none => simpa only [step,found,Option.elim_none] using thin
  | some p =>
    obtain ⟨b,_,g,rfl,_,hit⟩ := select_data found
    simpa only [step,found,Option.elim_some] using
      (replace_width (b := b) thin (fun r hr => ((replacement_shape thin hit).2 r hr).1))

theorem step_vars (k : Nat) (s : State) :
    (step k s).2.vars ⊆ s.2.vars := by
  cases found : select k s with
  | none => simp [step,found]
  | some p =>
    have thin := select_thin found
    obtain ⟨b,_,g,rfl,_,hit⟩ := select_data found
    simpa only [step,found,Option.elim_some] using
      (replace_vars (fun r hr => ((replacement_shape thin hit).2 r hr).2))

theorem step_decreases {k : Nat} {s : State} (h : step k s ≠ s) :
    (step k s).1.length < s.1.length := by
  cases found : select k s with
  | none => simp [step,found] at h
  | some p =>
    obtain ⟨b,_,g,rfl,nonempty,_⟩ := select_data found
    simpa only [step,found,Option.elim_some] using replace_decreases g nonempty

theorem iter_valid (k n : Nat) {s : State} (thin : ProjectedPins.Binary s.2) :
    ProjectedPins.Binary ((step k)^[n] s).2 ∧ (Satisfiable ((step k)^[n] s) ↔ Satisfiable s) := by
  induction n with
  | zero => exact ⟨thin,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_width k ih.1,(step_sat k ih.1).trans ih.2⟩

theorem close_fixed (k : Nat) (s : State) : step k (close k s) = close k s := by
  have fixed (n : Nat) (s : State) (enough : s.1.length ≤ n) :
      step k ((step k)^[n] s) = (step k)^[n] s := by
    induction n generalizing s with
    | zero =>
      change step k s = s
      by_contra changed
      have drop := step_decreases changed
      omega
    | succ n ih =>
      by_cases h : step k s = s
      · rw [Function.iterate_fixed h]
        exact h
      rw [Function.iterate_succ_apply]
      exact ih (step k s) (by have drop := step_decreases h; omega)
  exact fixed _ s le_rfl

theorem solve_exact {k : Nat} {s : State} {b : Bool} (hit : solve k s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solve at hit
  split at hit
  · rename_i okay
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp okay r hr)
    exact (finish_exact (iter_valid k s.1.length thin).1 hit).trans (iter_valid k s.1.length thin).2
  · contradiction

theorem solveSignals_exact {k : Nat} {f : Formula} {b : Bool} (hit : solveSignals k f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solve_exact hit).trans (compile_exact f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative
