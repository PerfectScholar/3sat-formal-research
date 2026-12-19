import ResidualAffineSignalExteriorParityCutAdvance

/-! Iterate the five-profile contraction to a fixed point. The iteration
budget counts distinct live labels and an unsuccessful scan is absorbing. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Closure

open Cslib Cslib.Logic.PL PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (outsideRows mem_outside)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites phase prepare)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (scaffold localState)

set_option maxRecDepth 7100
set_option maxHeartbeats 2800000

abbrev Run := State × Bool

def live (s : State) : Nat := (scaffold s).distinctVars.length

def tick (k : Nat) (q : Run) : Run :=
  if q.2 then q else (advance k q.1).elim (q.1,true) fun t => (t,false)

def closeRun (k : Nat) (s : State) : Run := (tick k)^[live s] (s,false)

def close (k : Nat) (s : State) : State := (closeRun k s).1

theorem tick_scope (k : Nat) (q : Run) : (scaffold (tick k q).1).vars ⊆ (scaffold q.1).vars := by
  cases halted : q.2
  · cases found : advance k q.1 with
    | none => simp [tick,halted,found]
    | some t => simpa only [tick,halted,Bool.false_eq_true,ite_false,found,Option.elim_some] using advance_scope found
  · simp [tick,halted]

theorem tick_valid (k : Nat) (q : Run) (thin : ProjectedPins.Binary q.1.2) :
    ProjectedPins.Binary (tick k q).1.2 ∧ (Satisfiable (tick k q).1 ↔ Satisfiable q.1) := by
  cases halted : q.2
  · cases found : advance k q.1 with
    | none => simpa [tick,halted,found] using thin
    | some t => simpa only [tick,halted,Bool.false_eq_true,ite_false,found,Option.elim_some] using
        And.intro (advance_width found) (advance_exact found)
  · simpa [tick,halted] using thin

private theorem iter_valid (k n : Nat) (q : Run) (thin : ProjectedPins.Binary q.1.2) :
    ProjectedPins.Binary ((tick k)^[n] q).1.2 ∧ (Satisfiable ((tick k)^[n] q).1 ↔ Satisfiable q.1) := by
  induction n with
  | zero => exact ⟨thin,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨width,preserve⟩ := tick_valid k _ ih.1
    exact ⟨width,preserve.trans ih.2⟩

theorem close_valid (k : Nat) {s : State} (thin : ProjectedPins.Binary s.2) :
    ProjectedPins.Binary (close k s).2 ∧ (Satisfiable (close k s) ↔ Satisfiable s) :=
  iter_valid k (live s) (s,false) thin

theorem close_scope (k : Nat) (s : State) : (scaffold (close k s)).vars ⊆ (scaffold s).vars := by
  have retain (n : Nat) : (scaffold ((tick k)^[n] (s,false)).1).vars ⊆ (scaffold s).vars := by
    induction n with
    | zero => exact List.Subset.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ used => ih (tick_scope k _ used)
  exact retain (live s)

theorem tick_absorbs {k : Nat} {q : Run} (halted : q.2 = true) : tick k q = q := by simp [tick,halted]

private theorem iter_halted (k n : Nat) (s : State) (halted : ((tick k)^[n] (s,false)).2 = true) :
    advance k ((tick k)^[n] (s,false)).1 = none := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at halted ⊢
    let q := (tick k)^[n] (s,false)
    change (tick k q).2 = true at halted
    change advance k (tick k q).1 = none
    cases was : q.2
    · cases found : advance k q.1 with
      | none => simp [tick,was,found]
      | some t => simp [tick,was,found] at halted
    · rw [tick_absorbs was]
      exact ih was

private theorem iter_active (k n : Nat) (s : State) (active : ((tick k)^[n] (s,false)).2 = false) :
    live ((tick k)^[n] (s,false)).1 + n ≤ live s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at active ⊢
    let q := (tick k)^[n] (s,false)
    change (tick k q).2 = false at active
    change live (tick k q).1 + (n + 1) ≤ live s
    cases was : q.2
    · cases found : advance k q.1 with
      | none => simp [tick,was,found] at active
      | some t =>
        have prior := ih was
        have shrink : live t < live q.1 := advance_decreases found
        simp only [tick,was,Bool.false_eq_true,ite_false,found,Option.elim_some]
        change live q.1 + n ≤ live s at prior
        omega
    · rw [tick_absorbs was,was] at active
      contradiction

theorem close_fixed (k : Nat) (s : State) : advance k (close k s) = none := by
  cases stop : (closeRun k s).2
  · have left := iter_active k (live s) s stop
    have zero : live (close k s) = 0 := by
      change live (close k s) + live s ≤ live s at left
      omega
    cases step : advance k (close k s) with
    | none => rfl
    | some t =>
      have shrink : live t < live (close k s) := advance_decreases step
      omega
  · exact iter_halted k (live s) s stop

theorem fixed_obstruction {k : Nat} {s : State} (thin : ProjectedPins.Binary s.2)
    (fixed : advance k s = none) {b : List Nat} (chosen : b ∈ sites s.1) (size : 2 ≤ b.length) :
    let ns := ports s b
    let ps := ProjectedPins.projection (outsideRows s.2 b) ns
    5 < ps.length ∨ ∃ p ∈ ps,phase k (prepare (localState s b) ns) p = none := by
  let ns := ports s b
  let ps := ProjectedPins.projection (outsideRows s.2 b) ns
  let saved := prepare (localState s b) ns
  change 5 < ps.length ∨ ∃ p ∈ ps,phase k saved p = none
  by_cases small : ps.length ≤ 5
  · right
    by_contra no
    have all : ∀ p ∈ ps,(phase k saved p).isSome = true := by
      intro p used
      exact Option.isSome_iff_ne_none.mpr (fun failed => no ⟨p,used,failed⟩)
    have outside : ProjectedPins.Binary (outsideRows s.2 b) := fun r hr => thin r (mem_outside.mp hr).1
    have inspected := (inspect_isSome_iff (k := k) (h := b.headD 0) (q := localState s b) (ns := ns) outside).mpr ⟨small,all⟩
    have picked : (offer k s b).isSome = true := by
      simpa only [offer,ite_eq_left size,Option.isSome_map] using inspected
    have fit : fits s.2 = true := List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
    have existsPacket : ((sites s.1).findSome? (offer k s)).isSome := List.findSome?_isSome_iff.mpr ⟨b,chosen,picked⟩
    have advanced : (advance k s).isSome = true := by
      simpa only [advance,select,ite_eq_left fit,Option.isSome_map] using existsPacket
    simp [fixed] at advanced
  · exact Or.inl (by omega)

def finishChain (k rank : Nat) (s : State) : Option Bool :=
  (finishMixed k rank s).orElse fun _ => (advance k s).bind fun t => finishMixed k rank (close k t)

def solveClosed (k rank : Nat) (s : State) : Option Bool :=
  (MixedSummary.solveClosed k rank s).orElse fun _ => (advance k s).bind (finishChain k rank)

def solve (k rank : Nat) (s : State) : Option Bool :=
  if fits s.2 then solveClosed k rank (Relative.close k s) else none

def solveSignals (k rank : Nat) (f : Formula) : Option Bool := solve k rank (compile f)

theorem finishChain_exact {k rank : Nat} {s : State} {b : Bool} (hit : finishChain k rank s = some b) :
    b = true ↔ Satisfiable s := by
  cases first : finishMixed k rank s with
  | some old =>
    have eq : old = b := Option.some.inj (by simpa only [finishChain,first,Option.orElse_some] using hit)
    subst b
    exact finishMixed_exact first
  | none =>
    have rest : (advance k s).bind (fun t => finishMixed k rank (close k t)) = some b := by
      simpa only [finishChain,first,Option.orElse_none] using hit
    obtain ⟨t,found,answer⟩ := Option.bind_eq_some_iff.mp rest
    exact (finishMixed_exact answer).trans ((close_valid k (advance_width found)).2.trans (advance_exact found))

theorem solveClosed_exact {k rank : Nat} {s : State} {b : Bool} (thin : ProjectedPins.Binary s.2)
    (hit : solveClosed k rank s = some b) : b = true ↔ Satisfiable s := by
  cases first : MixedSummary.solveClosed k rank s with
  | some old =>
    have eq : old = b := Option.some.inj (by simpa only [solveClosed,first,Option.orElse_some] using hit)
    subst b
    exact MixedSummary.solveClosed_exact thin first
  | none =>
    have rest : (advance k s).bind (finishChain k rank) = some b := by
      simpa only [solveClosed,first,Option.orElse_none] using hit
    obtain ⟨t,found,answer⟩ := Option.bind_eq_some_iff.mp rest
    exact (finishChain_exact answer).trans (advance_exact found)

theorem solve_exact {k rank : Nat} {s : State} {b : Bool} (hit : solve k rank s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solve at hit
  split at hit
  · rename_i okay
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp okay r hr)
    have closed := Relative.iter_valid k s.1.length thin
    exact (solveClosed_exact closed.1 hit).trans closed.2
  · contradiction

theorem solveSignals_exact {k rank : Nat} {f : Formula} {b : Bool} (hit : solveSignals k rank f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solve_exact hit).trans (compile_exact f)

theorem solveClosed_extends {k rank : Nat} {s : State} {b : Bool}
    (found : ParityCut.solveClosed k rank s = some b) : solveClosed k rank s = some b := by
  cases first : MixedSummary.solveClosed k rank s with
  | some old => simpa only [solveClosed,ParityCut.solveClosed,first,Option.orElse_some] using found
  | none =>
    have rest : (advance k s).bind (finishMixed k rank) = some b := by
      simpa only [ParityCut.solveClosed,first,Option.orElse_none] using found
    obtain ⟨t,step,answer⟩ := Option.bind_eq_some_iff.mp rest
    simp only [solveClosed,first,Option.orElse_none,step,Option.bind_some,finishChain,answer,Option.orElse_some]

theorem solve_extends {k rank : Nat} {s : State} {b : Bool} (found : ParityCut.solve k rank s = some b) :
    solve k rank s = some b := by
  unfold ParityCut.solve at found
  split at found
  · rename_i thin
    simp only [solve,thin,ite_true]
    exact solveClosed_extends found
  · contradiction

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Closure
