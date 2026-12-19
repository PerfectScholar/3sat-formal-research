import ResidualPhaseChoiceHellyCriticalNative
import ResidualBinaryBankDemandRadiusTernaryDenialAnchored

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.CriticalEntry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def afterPrepare (p : State × State) : Option Bool :=
  (ChoiceHelly.Critical.finish p.2).orElse fun _ => AnchoredEntry.afterPrepare p

def follow (s : State) : Option Bool :=
  (ChoiceHelly.Critical.finish s).orElse fun _ =>
    (ChoiceHelly.Anchored.finish s).orElse fun _ => afterPrepare (s,Factored.prepare s)

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

attribute [local irreducible] ChoiceHelly.Critical.finish in
theorem after_prepare_exact {s p : State} (unique : Unique s) (prepared : Unique p)
    (equiv : Model p ↔ Model s) {b : Bool} (hit : afterPrepare (s,p) = some b) : b = true ↔ ¬ Model s := by
  cases simplify : ChoiceHelly.Critical.finish p with
  | some bit =>
    have eq : bit = b := by simpa only [afterPrepare,simplify,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ (ChoiceHelly.Critical.finish_exact prepared simplify).trans (not_congr equiv)
  | none => exact AnchoredEntry.after_prepare_exact unique prepared equiv (by
      simpa only [afterPrepare,simplify,Option.orElse_none] using hit)

attribute [local irreducible] Factored.prepare ChoiceHelly.Critical.finish ChoiceHelly.Anchored.finish in
theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) : b = true ↔ ¬ Model s := by
  cases first : ChoiceHelly.Critical.finish s with
  | some bit =>
    have eq : bit = b := by simpa only [follow,first,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ ChoiceHelly.Critical.finish_exact unique first
  | none =>
    cases old : ChoiceHelly.Anchored.finish s with
    | some bit =>
      have eq : bit = b := by simpa only [follow,first,old,Option.orElse_none,Option.orElse_some,
        Option.some.injEq] using hit
      exact eq ▸ ChoiceHelly.Anchored.finish_exact unique old
    | none =>
      obtain ⟨well,equiv⟩ := Factored.prepare_exact unique
      exact after_prepare_exact unique well equiv (by simpa only [follow,first,old,Option.orElse_none] using hit)

theorem run_exact {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : Clause Nat} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped ns rows) {b : Bool}
    (hit : run (BinaryAffine.summary base ns) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base ns
  change (if BinaryAffine.blocked table [] then some true else follow (start table rows)) = some b at hit
  by_cases blocked : BinaryAffine.blocked table [] = true
  · apply Factored.run_exact width scope
    change Factored.run table rows = some b
    simpa only [Factored.run,blocked,ite_true] using (by simpa only [blocked,ite_true] using hit : some true = some b)
  · have yes := ChoicePath.unblocked_iff width (names := ns) (pins := []) (by simp)
    obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blocked)
    have done : follow (start table rows) = some b := by rwa [ite_eq_right blocked] at hit
    exact (follow_exact (start_unique table rows) done).trans (not_congr (start_exact width ⟨a,core⟩ scope))

private abbrev C := encCNF
private abbrev S := encPair (encList (encPair BatchBinary.encRow encUnary))
  (encList (encPair (encPair encUnary BatchBinary.encLit) (encPair encUnary BatchBinary.encLit)))
private abbrev O := encOption encBool

attribute [local irreducible] ComputableInPolyTime

theorem after_prepare_poly : ComputableInPolyTime afterPrepare (encPair S S) O :=
  AnchoredEntry.or_else_poly (ChoiceHelly.Critical.finish_poly.comp (snd S S)) AnchoredEntry.after_prepare_poly

theorem follow_poly : ComputableInPolyTime follow S O :=
  AnchoredEntry.or_else_poly ChoiceHelly.Critical.finish_poly (AnchoredEntry.or_else_poly ChoiceHelly.Anchored.finish_poly
    (after_prepare_poly.comp (id'.prod Factored.prepare_poly)))

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2) (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := BatchBinary.encRow) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.CriticalEntry

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialCritical

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.CriticalEntry (run run_exact run_poly)

def probe := Functional.probeUsing run

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := run) run_exact done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := run) run_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialCritical
