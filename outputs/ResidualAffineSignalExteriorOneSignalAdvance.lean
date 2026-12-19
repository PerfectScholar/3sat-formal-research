import ResidualAffineSignalExteriorOneSignal
import ResidualAffineSignalExteriorParityClosure

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal

open Cslib Cslib.Logic.PL PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names outsideRows mem_outside mem_local)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context (Phases)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites phase prepare replies positives positives_iff phase_exact Extends)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (scaffold localState)
open ParityCut (InspectInput PhaseInput setSignal)

set_option maxRecDepth 7200
set_option maxHeartbeats 4000000

def summarizeAnswered (k : Nat) (q : PhaseInput) : Option State :=
  let answers := replies k (prepare q.2.1 q.2.2.1) q.2.2.2
  if answers.all (fun r => r.2.isSome) then
    summarizeWithSignal (q.1,q.2.2.1,q.2.2.2,positives answers)
  else none

def inspect (k : Nat) (q : InspectInput) : Option State :=
  (ProjectedPins.run (q.1,7) q.2.2.2).bind fun ps => summarizeAnswered k (q.2.1,q.2.2.1,q.2.2.2,ps)

private theorem inspect_data {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat} {g : State}
    (hit : inspect k (base,h,q,ns) = some g) :
    ∃ ps,ProjectedPins.run (base,7) ns = some ps ∧
      (replies k (prepare q ns) ps).all (fun r => r.2.isSome) = true ∧
      summarizeWithSignal (h,ns,ps,positives (replies k (prepare q ns) ps)) = some g := by
  obtain ⟨ps,listed,result⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only [summarizeAnswered] at result
  split at result
  · exact ⟨ps,listed,by assumption,result⟩
  · contradiction

theorem inspect_scope {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat} {g : State}
    (hit : inspect k (base,h,q,ns) = some g) : Scoped g (h::ns) := by
  obtain ⟨_,_,_,done⟩ := inspect_data hit
  exact summarizeWithSignal_scope done

theorem inspect_exact {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat} {g : State}
    (thin : ProjectedPins.Binary base) (binary : ProjectedPins.Binary q.2) (fresh : h ∉ ns)
    (hit : inspect k (base,h,q,ns) = some g) (a : Nat → Bool) (valid : base.eval a = true) :
    (∃ b,Model g (setSignal h b a)) ↔ Extends q ns a := by
  obtain ⟨ps,listed,answered,done⟩ := inspect_data hit
  let p := ns.map fun v => (v,a v)
  have present : p ∈ ps := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin ns p).mpr ⟨a,valid,rfl⟩
  let saved := prepare q ns
  have test : (p,phase k saved p) ∈ replies k saved ps := List.mem_map_of_mem present
  obtain ⟨b,reply⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp answered _ test)
  change phase k saved p = some b at reply
  have inScope : ∀ l ∈ p,l.1 ∈ ns := by simp [p]
  rw [summarizeWithSignal_models fresh done a present,positives_iff present,reply,Option.some.injEq,
    phase_exact binary inScope reply]
  simp [Extends,p]

def offer (k : Nat) (s : State) (b : Names) : Option MixedPacket :=
  if 2 ≤ b.length then
    (inspect k (outsideRows s.2 b,b.headD 0,localState s b,ports s b)).map (b,·)
  else none

def select (k : Nat) (s : State) : Option MixedPacket :=
  if fits s.2 then (sites s.1).findSome? (offer k s) else none

def advance (k : Nat) (s : State) : Option State := (select k s).map (replaceMixed s)

private theorem select_data {k : Nat} {s : State} {p : MixedPacket} (found : select k s = some p) :
    ProjectedPins.Binary s.2 ∧ ∃ b ∈ sites s.1,∃ g,p = (b,g) ∧ 2 ≤ b.length ∧
      inspect k (outsideRows s.2 b,b.headD 0,localState s b,ports s b) = some g := by
  unfold select at found
  split at found
  · rename_i fit
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp fit r hr)
    obtain ⟨b,site,hit⟩ := List.exists_of_findSome?_eq_some found
    unfold offer at hit
    split at hit
    · rename_i size
      obtain ⟨g,done,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨thin,b,site,g,rfl,size,done⟩
    · contradiction
  · contradiction

theorem advance_decreases {k : Nat} {s t : State} (found : advance k s = some t) :
    (scaffold t).distinctVars.length < (scaffold s).distinctVars.length := by
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨_,b,site,g,rfl,size,hit⟩ := select_data selected
  exact ParityCut.replacement_decreases site size (inspect_scope hit)

theorem advance_exact {k : Nat} {s t : State} (found : advance k s = some t) :
    Satisfiable t ↔ Satisfiable s := by
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨thin,b,site,g,rfl,size,hit⟩ := select_data selected
  have inside := ParityCut.head_mem size
  exact ParityCut.replacement_sat site inside fun a valid => inspect_exact
    (fun r hr => thin r (mem_outside.mp hr).1) (fun r hr => thin r (mem_local.mp hr).1)
    (fun used => (ports_exact.mp used).2 inside) hit a valid

def solveClosed (k rank : Nat) (s : State) : Option Bool :=
  (ParityCut.Closure.solveClosed k rank s).orElse fun _ => (advance k s).bind (finishMixed k rank)

def solve (k rank : Nat) (s : State) : Option Bool :=
  if fits s.2 then solveClosed k rank (Relative.close k s) else none

def solveSignals (k rank : Nat) (f : Formula) : Option Bool := solve k rank (compile f)

theorem solveClosed_exact {k rank : Nat} {s : State} {b : Bool} (thin : ProjectedPins.Binary s.2)
    (hit : solveClosed k rank s = some b) : b = true ↔ Satisfiable s := by
  cases old : ParityCut.Closure.solveClosed k rank s with
  | some previous =>
    have eq : previous = b := Option.some.inj (by simpa only [solveClosed,old,Option.orElse_some] using hit)
    subst b
    exact ParityCut.Closure.solveClosed_exact thin old
  | none =>
    have next : (advance k s).bind (finishMixed k rank) = some b := by
      simpa only [solveClosed,old,Option.orElse_none] using hit
    obtain ⟨t,found,verdict⟩ := Option.bind_eq_some_iff.mp next
    exact (finishMixed_exact verdict).trans (advance_exact found)

theorem solve_exact {k rank : Nat} {s : State} {b : Bool} (hit : solve k rank s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solve at hit
  split at hit
  · rename_i ready
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp ready r hr)
    have closed := Relative.iter_valid k s.1.length thin
    exact (solveClosed_exact closed.1 hit).trans closed.2
  · contradiction

theorem solveSignals_exact {k rank : Nat} {f : Formula} {b : Bool} (hit : solveSignals k rank f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solve_exact hit).trans (compile_exact f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal
