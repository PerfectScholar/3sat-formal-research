import ResidualAffinePrivateDenialRun
import ResidualSeedAutarkyCompactBoundaryTablesQuartetParityControls

namespace CanonicalResidual.AffinePrivateDenialPair.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open QuartetParity.Controls (nae corrections)

def compatible : AffineDenialHullFeedback.Denials :=
  [[⟨[0,1,2],false⟩],[⟨[0,1,3],true⟩]]

def opposing : AffineDenialHullFeedback.Denials :=
  [[⟨[0,1,2],false⟩],[⟨[0,1,2],true⟩]]

def sharedThree : AffineDenialHullFeedback.Agenda :=
  (([1,2,3,4] : List Nat).map fun v => [(v,true),(v,false)],
    [[⟨[0,1,2],false⟩],[⟨[0,1,3],false⟩],[⟨[0,1,4],false⟩]])

def raw : CNF Nat := [[0,1,2],[0,1,3],[0,2,3],[1,2,3]].flatMap nae

def equations := QuartetParity.learn raw ++ CoverEliminate.AffineFrame.frame (Closure.pack raw)

def correctionsCNF := corrections ([],raw)

def rawDemands := AffinePreparedDenialTerminal.demands
  (AffinePreparedDenialTerminal.catalog (AffineSharedElimination.Update.prepare equations)) correctionsCNF

theorem raw_sat : raw.Satisfiable := ⟨fun v => v == 1 || v == 2,by decide +kernel⟩

def fork : AffineDenialHullFeedback.Denials :=
  [[⟨[0],false⟩],[⟨[0],true⟩,⟨[1],false⟩],[⟨[0],true⟩,⟨[2],false⟩]]

def canExtend (a : Nat → Bool) : Prop :=
  ∃ b : Bool,∀ d ∈ fork, ¬ d.Holds (Function.update a 0 b)

theorem fork_projection (a : Nat → Bool) :
    canExtend a ↔ a 1 = true ∧ a 2 = true := by
  have branch (b : Bool) :
      (∀ d ∈ fork, ¬ d.Holds (Function.update a 0 b)) ↔
        b = true ∧ a 1 = true ∧ a 2 = true := by
    cases b <;> cases x : a 1 <;> cases y : a 2 <;>
      simp [fork,AffineSystem.Holds,AffineEquation.Holds,Function.update,x,y,Bool.zero_eq_false]
  simp only [canExtend,branch]
  exact ⟨fun ⟨_,_,x,y⟩ => ⟨x,y⟩,fun ⟨x,y⟩ => ⟨true,rfl,x,y⟩⟩

theorem fork_complement_not_affine :
    ¬ ∃ d : XORSAT.System,∀ a : Nat → Bool,d.Holds a ↔ ¬ canExtend a := by
  rintro ⟨d,represents⟩
  let z : Nat → Bool := fun _ => false
  let x : Nat → Bool := fun v => v == 1
  let y : Nat → Bool := fun v => v == 2
  have hz : d.Holds z := (represents z).mpr (by rw [fork_projection]; decide)
  have hx : d.Holds x := (represents x).mpr (by rw [fork_projection]; decide)
  have hy : d.Holds y := (represents y).mpr (by rw [fork_projection]; decide)
  have joined := PhaseJoin.AffineWidthTwo.mix3 hz hx hy
  refine (represents _).mp joined ((fork_projection _).mpr ?_)
  decide

#print axioms raw_sat
#print axioms fork_projection
#print axioms fork_complement_not_affine

end CanonicalResidual.AffinePrivateDenialPair.Controls
