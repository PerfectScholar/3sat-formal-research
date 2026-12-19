import ResidualSeedAutarkyCompactBoundaryTablesPolarity
import ResidualProbeSharedSeedPairCoverEliminateGaugeGrouping

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge

open Cslib.Logic.PL
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

set_option maxRecDepth 21500
set_option maxHeartbeats 4300000

def finish (ts : CoverEliminate.Network) : Option Bool :=
  (order (CoverEliminate.Scope.erase ts)).bind fun ps => CoverEliminate.Order.answer 0 3 ps ts

def afterPolarity (ts : CoverEliminate.Network) : Option Bool :=
  (finish ts).orElse fun _ => finish (CoverEliminate.Stabilizer.reduce (CoverEliminate.Stabilizer.merged ts))

def evaluation (boxes : List Tile) (v : Nat) : Option Bool :=
  afterPolarity (CoverEliminate.Polarity.compress (network boxes v))

def probe (f : CNF Nat) (v : Nat) : Option Bool :=
  (Polarity.build f).bind fun boxes => evaluation boxes v

private theorem finish_exact {ts : CoverEliminate.Network} {b : Bool} (ready : finish ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  obtain ⟨ps,_,done⟩ := Option.bind_eq_some_iff.mp ready
  exact CoverEliminate.Order.answer_exact done

theorem afterPolarity_exact {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (ready : afterPolarity ts = some b) :
    b = true ↔ CoverEliminate.Within 0 ts := by
  cases first : finish ts with
  | some answer => exact finish_exact (by simpa only [afterPolarity,first,Option.orElse_some] using ready)
  | none =>
    have done : finish (CoverEliminate.Stabilizer.reduce (CoverEliminate.Stabilizer.merged ts)) = some b :=
      by simpa only [afterPolarity,first,Option.orElse_none] using ready
    exact (finish_exact done).trans
      ((CoverEliminate.Stabilizer.reduce_exact (CoverEliminate.Stabilizer.merged_bounded width)).trans
        (CoverEliminate.Stabilizer.merged_exact width))

theorem probe_exact {f : CNF Nat} {v : Nat} {b : Bool} (ready : probe f v = some b) :
    b = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  obtain ⟨boxes,built,answer⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨width,h⟩ := Polarity.build_exact built v
  exact (afterPolarity_exact (CoverEliminate.Polarity.compress_bounded width) answer).trans
    ((CoverEliminate.Polarity.compress_exact width).trans h)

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

#print axioms afterPolarity_exact
#print axioms probe_exact
#print axioms sat_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge
