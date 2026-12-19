import ResidualSameScopeClosedHornTables
import ResidualPinnedBalancedPaddingPhasesNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open LocalClauseRepair
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2700000

abbrev Rows := CNF Nat

private theorem horn_meet {f : Rows} (horn : f.IsHorn) :
    HornProjection.Closed true (fun a => f.eval a = true) := by
  apply HornProjection.one_sign_closed
  intro r used
  have same : HornProjection.selected true r = r.filter Prod.snd := by
    unfold HornProjection.selected
    exact List.filter_congr (fun ⟨v,b⟩ _ => by cases b <;> rfl)
  simpa only [HornProjection.AtMostOne,same,Clause.IsHorn] using horn r used

theorem local_horn_exact {t : Table} (small : t.1.length ≤ 3) (m : Nat → Bool) :
    (PolarityChange.formula m (primeRows t)).IsHorn ↔
      HornProjection.Closed true (fun a => Fits t (PolarityChange.assignment m a)) := by
  have models (a : Nat → Bool) :
      (PolarityChange.formula m (primeRows t)).eval a = true ↔ Fits t (PolarityChange.assignment m a) := by
    rw [PolarityChange.formula_eval,prime_rows_exact small]
  constructor
  · intro horn a b aGood bGood
    exact (models _).mp (horn_meet horn a b ((models _).mpr aGood) ((models _).mpr bGood))
  · intro meet r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hq
    exact PrimeProjection.prime_renames_to_horn (lowered_prime small ho) meet

theorem common_horn_exact {ts : Tables} (small : Small ts) (m : Nat → Bool) :
    (PolarityChange.formula m (compile ts)).IsHorn ↔
      ∀ t ∈ ts,HornProjection.Closed true (fun a => Fits t (PolarityChange.assignment m a)) := by
  have split : (PolarityChange.formula m (compile ts)).IsHorn ↔
      ∀ t ∈ ts,(PolarityChange.formula m (primeRows t)).IsHorn := by
    simp only [CNF.IsHorn,PolarityChange.formula,List.forall_mem_map,compile,List.forall_mem_flatMap]
  rw [split]
  exact forall_congr' (fun t => imp_congr_right (fun used => local_horn_exact (small t used) m))

def ready (f : Rows) : Rows := compile (sharedClose (tables f))

theorem ready_eval {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (ready f).eval a = true ↔ f.eval a = true := by
  rw [ready,shared_close_exact]
  exact (compile_exact (close_small (tables_small width)) a).trans
    ((close_exact _ a).trans (tables_exact width a))

theorem ready_orientation_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (m : Nat → Bool) :
    (PolarityChange.formula m (ready f)).IsHorn ↔
      ∀ t ∈ close (tables f),HornProjection.Closed true (fun a => Fits t (PolarityChange.assignment m a)) := by
  rw [ready,shared_close_exact]
  exact common_horn_exact (close_small (tables_small width)) m

def run (f : Rows) : Option Bool :=
  if narrow f then Orientation.decideHorn (ready f) else none

theorem run_exact {f : Rows} {b : Bool} (hit : run f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold run at hit
  split at hit
  next valid =>
    have width := (narrow_exact f).mp valid
    have answer := ((Orientation.decideHorn_spec _ _).mp hit).2
    change b = true ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    rw [and_iff_right width]
    exact answer.trans (exists_congr (ready_eval width))
  next => contradiction

namespace Phase
export PinnedBalancedPadding.Phases (board solve_exact solve_poly board_poly project_of_certificate board_exact)
end Phase

def phaseRecover (f : Rows) : Option Rows :=
  if run (Phase.board f) == some true then some (PinnedBalancedPadding.strip f) else none

theorem phase_recover_exact {f g : Rows} (hit : phaseRecover f = some g) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ DenseLinearPadding.home = a ∧ f.eval b = true) ↔ g.eval a = true := by
  unfold phaseRecover at hit
  split at hit
  next yes =>
    injection hit with eq
    rw [← eq]
    have accepted : run (Phase.board f) = some true := beq_iff_eq.mp yes
    obtain ⟨p,good⟩ := ((run_exact accepted).mp rfl).2
    exact Phase.project_of_certificate ((Phase.board_exact ..).mp good) a
  next => contradiction

def tryPhase (f : Rows) : Option Bool :=
  if narrow f then (phaseRecover f).bind PinnedBalancedPadding.Phases.solve else none

private theorem try_phase_exact {f : Rows} {b : Bool} (hit : tryPhase f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryPhase at hit
  split at hit
  next small =>
    cases got : phaseRecover f with
    | none => simp [got] at hit
    | some g =>
      have decided : PinnedBalancedPadding.Phases.solve g = some b :=
        by simpa only [got,Option.bind_some] using hit
      have width := (narrow_exact f).mp small
      have stripped : g = PinnedBalancedPadding.strip f := by
        unfold phaseRecover at got
        split at got
        · exact (Option.some.inj got).symm
        · contradiction
      have thin : ∀ r ∈ g,r.length ≤ 3 := by
        intro r hr
        rw [stripped] at hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        simpa only [Clause.relabel,List.length_map] using width s (List.mem_filter.mp hs).1
      have exactSat : g.Satisfiable ↔ f.Satisfiable := by
        constructor
        · rintro ⟨a,model⟩
          obtain ⟨a',_,good⟩ := (phase_recover_exact got a).mpr model
          exact ⟨a',good⟩
        · rintro ⟨a,model⟩
          exact ⟨a ∘ DenseLinearPadding.home,(phase_recover_exact got _).mp ⟨a,rfl,model⟩⟩
      refine (Phase.solve_exact decided).trans ?_
      change ((∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rwa [and_iff_right thin,and_iff_right width]
  next => contradiction

def tryLocal (f : Rows) : Option Bool :=
  (run f).orElse (fun _ => tryPhase f)

def solve (f : Rows) : Option Bool :=
  (PinnedBalancedPadding.Phases.solve f).orElse (fun _ => tryLocal f)

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases early : PinnedBalancedPadding.Phases.solve f with
  | none =>
    cases localResult : run f with
    | none => exact try_phase_exact (by simpa only [solve,tryLocal,early,localResult,Option.orElse_none] using hit)
    | some c => exact run_exact (localResult.trans (by
        simpa only [solve,tryLocal,early,localResult,Option.orElse_none,Option.orElse_some] using hit))
  | some c =>
    exact Phase.solve_exact (early.trans (by simpa only [solve,early,Option.orElse_some] using hit))

theorem solve_retains {f : Rows} {b : Bool} (old : PinnedBalancedPadding.Phases.solve f = some b) :
    solve f = some b := by simp only [solve,old,Option.orElse_some]

#print axioms local_horn_exact
#print axioms common_horn_exact
#print axioms ready_eval
#print axioms ready_orientation_exact
#print axioms run_exact
#print axioms phase_recover_exact
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn
