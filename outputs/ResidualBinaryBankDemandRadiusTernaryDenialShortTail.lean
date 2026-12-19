import ResidualPhaseChoiceHellyShortTailNative
import ResidualBinaryBankDemandRadiusTernaryDenialCritical

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.ShortTailEntry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoiceHelly.Critical

def afterPrepare (p : State × State) : Option Bool :=
  (ShortTail.finish p.2).orElse fun _ => CriticalEntry.afterPrepare p

def follow (s : State) : Option Bool :=
  (ShortTail.finish s).orElse fun _ =>
    (ChoiceHelly.Critical.finish s).orElse fun _ =>
      (ChoiceHelly.Anchored.finish s).orElse fun _ => afterPrepare (s,Factored.prepare s)

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 2900000
set_option maxRecDepth 11000

private theorem either_exact {accepted : Prop} {first fallback : Option Bool}
    (early : ∀ {b}, first = some b → (b = true ↔ accepted))
    (late : ∀ {b}, fallback = some b → (b = true ↔ accepted))
    {b : Bool} (hit : (first.orElse fun _ => fallback) = some b) : b = true ↔ accepted := by
  cases first with
  | none => exact late hit
  | some bit =>
    have same : bit = b := Option.some.inj hit
    exact same ▸ early rfl

theorem after_prepare_exact {s p : State} (unique : Unique s) (prepared : Unique p)
    (equiv : Model p ↔ Model s) {b : Bool} (hit : afterPrepare (s,p) = some b) : b = true ↔ ¬ Model s :=
  either_exact (fun ok => (ShortTail.finish_exact prepared ok).trans (not_congr equiv))
    (CriticalEntry.after_prepare_exact unique prepared equiv) hit

attribute [local irreducible] Factored.prepare ShortTail.finish ChoiceHelly.Critical.finish ChoiceHelly.Anchored.finish in
theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) : b = true ↔ ¬ Model s := by
  obtain ⟨well,equiv⟩ := Factored.prepare_exact unique
  exact either_exact (ShortTail.finish_exact unique)
    (either_exact (ChoiceHelly.Critical.finish_exact unique)
      (either_exact (ChoiceHelly.Anchored.finish_exact unique) (after_prepare_exact unique well equiv))) hit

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
  AnchoredEntry.or_else_poly (ShortTail.finish_poly.comp (snd S S)) CriticalEntry.after_prepare_poly

theorem follow_poly : ComputableInPolyTime follow S O :=
  AnchoredEntry.or_else_poly ShortTail.finish_poly (AnchoredEntry.or_else_poly ChoiceHelly.Critical.finish_poly
    (AnchoredEntry.or_else_poly ChoiceHelly.Anchored.finish_poly (after_prepare_poly.comp (id'.prod Factored.prepare_poly))))

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2) (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := BatchBinary.encRow) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

def followWith (solve : State → Option Bool) (s : State) : Option Bool :=
  (solve s).orElse fun _ =>
    (ShortTail.finish s).orElse fun _ =>
      (ChoiceHelly.Critical.finish s).orElse fun _ =>
        (ChoiceHelly.Anchored.finish s).orElse fun _ =>
          let p := Factored.prepare s
          (solve p).orElse fun _ => afterPrepare (s,p)

def runWith (solve : State → Option Bool) (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else followWith solve (start t rows)

attribute [local irreducible] Factored.prepare ShortTail.finish ChoiceHelly.Critical.finish ChoiceHelly.Anchored.finish in
theorem follow_with_exact {solve : State → Option Bool}
    (sound : ∀ {s}, Unique s → ∀ {b}, solve s = some b → (b = true ↔ ¬ Model s))
    {s : State} (unique : Unique s) {b : Bool} (hit : followWith solve s = some b) : b = true ↔ ¬ Model s := by
  obtain ⟨well,equiv⟩ := Factored.prepare_exact unique
  have staged {a : Bool} (out : ((solve (Factored.prepare s)).orElse fun _ => afterPrepare (s,Factored.prepare s)) = some a) :
      a = true ↔ ¬ Model s :=
    either_exact (fun hit => (sound well hit).trans (not_congr equiv)) (after_prepare_exact unique well equiv) out
  exact either_exact (sound unique) (either_exact (ShortTail.finish_exact unique)
    (either_exact (ChoiceHelly.Critical.finish_exact unique) (either_exact (ChoiceHelly.Anchored.finish_exact unique) staged))) hit

theorem run_with_exact {solve : State → Option Bool}
    (sound : ∀ {s}, Unique s → ∀ {b}, solve s = some b → (b = true ↔ ¬ Model s))
    {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : Clause Nat} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped ns rows) {b : Bool}
    (hit : runWith solve (BinaryAffine.summary base ns) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base ns
  change (if BinaryAffine.blocked table [] then some true else followWith solve (start table rows)) = some b at hit
  by_cases blocked : BinaryAffine.blocked table [] = true
  · apply Factored.run_exact width scope
    change Factored.run table rows = some b
    simpa only [Factored.run,blocked,ite_true] using (by simpa only [blocked,ite_true] using hit : some true = some b)
  · have yes := ChoicePath.unblocked_iff width (names := ns) (pins := []) (by simp)
    obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blocked)
    have done : followWith solve (start table rows) = some b := by rwa [ite_eq_right blocked] at hit
    exact (follow_with_exact sound (start_unique table rows) done).trans (not_congr (start_exact width ⟨a,core⟩ scope))

theorem follow_with_poly {solve : State → Option Bool} (solver : ComputableInPolyTime solve S O) :
    ComputableInPolyTime (followWith solve) S O := by
  have second := AnchoredEntry.or_else_poly (solver.comp (snd S S)) after_prepare_poly
  exact AnchoredEntry.or_else_poly solver (AnchoredEntry.or_else_poly ShortTail.finish_poly
    (AnchoredEntry.or_else_poly ChoiceHelly.Critical.finish_poly (AnchoredEntry.or_else_poly ChoiceHelly.Anchored.finish_poly
      (second.comp (id'.prod Factored.prepare_poly)))))

theorem run_with_poly {solve : State → Option Bool} (solver : ComputableInPolyTime solve S O) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => runWith solve p.1 p.2) (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := BatchBinary.encRow) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) ((follow_with_poly solver).comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.ShortTailEntry

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialShortTail

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.ShortTailEntry (run run_exact run_poly)

def probe := Functional.probeUsing run

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := run) run_exact done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := run) run_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialShortTail
