import ResidualAffineDenialHullFeedbackRun
import ResidualSeedAutarkyCompactBoundaryTablesPreparedDenialControls

namespace CanonicalResidual.AffineDenialHullFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open QuartetParity.Controls (nae corrections)
open AffineSharedElimination.Update (prepare)

set_option maxRecDepth 22000

def positive : Denials :=
  [[⟨[0],true⟩],[⟨[0,1,2],false⟩],[⟨[1,2,3],false⟩]]

def negative : Denials := positive ++ [[⟨[1,2,3],true⟩]]

def singleWide : Denials := [[⟨[0,1,2],true⟩]]

def rounds (ds : Denials) : List (Nat × Option Bool) :=
  let s := initial ds
  let t := advance s
  let u := advance t
  [s,t,u].map fun x => (x.2.length,inspect x)

def raw : CNF Nat :=
  [[0,1,2],[0,1,3],[0,2,3],[1,2,3]].flatMap nae ++
    [[(1,true),(4,true)],[(1,true),(4,false)]]

def equations : XORSAT.System :=
  QuartetParity.learn raw ++ CoverEliminate.AffineFrame.frame (Closure.pack raw)

def correctionsCNF := corrections ([],raw)

def rawDemands := AffinePreparedDenialTerminal.demands
  (AffinePreparedDenialTerminal.catalog (AffineSharedElimination.Update.prepare equations)) correctionsCNF

theorem single_wide_sat : ∃ a : Nat → Bool,∀ d ∈ singleWide, ¬ d.Holds a := by
  refine ⟨fun _ => false,?_⟩
  intro d hd model
  obtain rfl : d = [⟨[0,1,2],true⟩] := List.mem_singleton.mp hd
  have impossible : false = true := model _ List.mem_cons_self
  cases impossible

theorem raw_sat : raw.Satisfiable :=
  ⟨fun v => v == 1 || v == 2,by decide +kernel⟩

#print axioms single_wide_sat
#print axioms raw_sat

end CanonicalResidual.AffineDenialHullFeedback.Controls
