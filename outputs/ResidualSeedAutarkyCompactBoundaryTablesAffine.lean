import ResidualSeedAutarkyCompactBoundaryTablesClosure
import ResidualProbeSharedSeedPairCoverEliminateAffineCorrection
import ResidualAffineBinaryAbsorptionNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open CoverEliminate.AffineFrame (prepareFrame withTape corrections)

set_option maxRecDepth 23500
set_option maxHeartbeats 5200000
attribute [local irreducible] AffineBinaryAbsorption.solveBinary

def decideLive (s : AffineAbsorption.State) : Option Bool :=
  if s.2.isEmpty then some true else AffineBinaryAbsorption.solveBinary s

def solve (ts : CoverEliminate.Network) : Option Bool :=
  let eqs := CoverEliminate.AffineFrame.frame ts
  let tape := prepareFrame eqs
  if AffineSharedElimination.Update.accepts tape [] then
    decideLive (eqs,CoverEliminate.Clauses.decode (withTape tape ts))
  else some false

def afterMerge (ts : CoverEliminate.Network) : Option Bool :=
  (solve ts).orElse (fun _ => Closure.finishStable (CoverEliminate.Stabilizer.reduce ts))

def afterPolarity (ts : CoverEliminate.Network) : Option Bool :=
  (Gauge.finish ts).orElse (fun _ => afterMerge (CoverEliminate.Stabilizer.merged ts))

def evaluation (boxes : List Tile) (v : Nat) : Option Bool :=
  afterPolarity (CoverEliminate.Polarity.compress (network boxes v))

def probe (f : CNF Nat) (v : Nat) : Option Bool :=
  (Polarity.build f).bind fun boxes => evaluation boxes v

theorem state_exact {ts : CoverEliminate.Network} (width : CoverEliminate.Polarity.Bounded ts) :
    Satisfiable (CoverEliminate.AffineFrame.frame ts,CoverEliminate.Clauses.decode (corrections ts)) ↔ CoverEliminate.Within 0 ts := by
  constructor
  · rintro ⟨a,core,extra⟩
    exact ⟨(CoverEliminate.names ts).filter a,(CoverEliminate.AffineFrame.model_exact width a).mp ⟨core,extra⟩⟩
  · rintro ⟨k,works⟩
    have respected : CoverEliminate.energy ts ((CoverEliminate.names ts).filter k.contains) =
        CoverEliminate.energy ts k :=
      CoverEliminate.energy_congr (fun v hv => by simp [hv])
    obtain ⟨core,extra⟩ := (CoverEliminate.AffineFrame.model_exact width k.contains).mpr (respected.symm ▸ works)
    exact ⟨k.contains,core,extra⟩

theorem decideLive_exact {s : AffineAbsorption.State} {b : Bool}
    (consistent : XORSAT.Satisfiable s.1) (ready : decideLive s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases empty : s.2.isEmpty = true
  · have answer : true = b := Option.some.inj (by simpa only [decideLive,empty,ite_true] using ready)
    obtain ⟨a,model⟩ := consistent
    have eq := List.isEmpty_iff.mp empty
    exact iff_of_true answer.symm ⟨a,model,by simp [eq,CNF.eval_nil]⟩
  · exact AffineBinaryAbsorption.solveBinary_exact
      (by simpa only [decideLive,ite_eq_right empty] using ready)

theorem solve_exact {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (ready : solve ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  let s : AffineAbsorption.State := (CoverEliminate.AffineFrame.frame ts,CoverEliminate.Clauses.decode (corrections ts))
  have state : Satisfiable s ↔ CoverEliminate.Within 0 ts := state_exact width
  change (if AffineSharedElimination.Update.accepts (CoverEliminate.AffineFrame.prepare ts) [] then decideLive s else some false) = some b at ready
  by_cases live : AffineSharedElimination.Update.accepts (CoverEliminate.AffineFrame.prepare ts) [] = true
  · have hit : decideLive s = some b := by simpa only [live,ite_true] using ready
    exact (decideLive_exact ((CoverEliminate.AffineFrame.prepare_live ts).mp live) hit).trans state
  · have answer : false = b := Option.some.inj (by simpa only [ite_eq_right live] using ready)
    refine iff_of_false (answer.symm ▸ Bool.false_ne_true) ?_
    intro within
    obtain ⟨a,core,_⟩ := state.mpr within
    exact live ((CoverEliminate.AffineFrame.prepare_live ts).mpr ⟨a,core⟩)

theorem afterMerge_exact {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (ready : afterMerge ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  cases prior : solve ts with
  | some original =>
    exact solve_exact width (by simpa only [afterMerge,prior,Option.orElse_some,Option.some.injEq] using ready)
  | none =>
    have hit : Closure.finishStable (CoverEliminate.Stabilizer.reduce ts) = some b :=
      by simpa only [afterMerge,prior,Option.orElse_none] using ready
    exact (Closure.finishStable_exact (CoverEliminate.Stabilizer.reduce_bounded width) hit).trans
      (CoverEliminate.Stabilizer.reduce_exact width)

theorem afterPolarity_exact {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (ready : afterPolarity ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  cases prior : Gauge.finish ts with
  | none =>
    have hit : afterMerge (CoverEliminate.Stabilizer.merged ts) = some b :=
      by simpa only [afterPolarity,prior,Option.orElse_none] using ready
    exact (afterMerge_exact (CoverEliminate.Stabilizer.merged_bounded width) hit).trans
      (CoverEliminate.Stabilizer.merged_exact width)
  | some answer =>
    have hit : Gauge.finish ts = some b := by
      simpa only [afterPolarity,prior,Option.orElse_some] using ready
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp hit
    exact CoverEliminate.Order.answer_exact done

theorem probe_exact {f : CNF Nat} {v : Nat} {b : Bool} (hit : probe f v = some b) :
    b = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  obtain ⟨boxes,admitted,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨small,exactly⟩ := Polarity.build_exact admitted v
  exact (afterPolarity_exact (CoverEliminate.Polarity.compress_bounded small) done).trans
    ((CoverEliminate.Polarity.compress_exact small).trans exactly)

def sat (f : CNF Nat) : Option Bool := probe f (BinaryTorsoPath.Cycle.fresh f)

theorem sat_exact {f : CNF Nat} {b : Bool} (ready : sat f = some b) :
    b = true ↔ f.Satisfiable := by
  rw [probe_exact ready]
  constructor
  · rintro ⟨a,model,_⟩
    exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    let v := BinaryTorsoPath.Cycle.fresh f
    let changed := Function.update a v true
    have same : ∀ x ∈ f.vars,changed x = a x := by
      intro x hx
      apply Function.update_of_ne
      intro eq
      apply BinaryTorsoPath.Cycle.fresh_absent f
      change v ∈ f.vars
      simpa only [← eq] using hx
    exact ⟨changed,(CNF.eval_congr same).trans model,Function.update_self _ _ _⟩

#print axioms state_exact
#print axioms solve_exact
#print axioms afterMerge_exact
#print axioms afterPolarity_exact
#print axioms probe_exact
#print axioms sat_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine
