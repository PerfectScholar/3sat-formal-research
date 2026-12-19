import ResidualPhaseChoiceHellyAnchoredNative
import ResidualBinaryBankDemandRadiusTernaryDenialFactoredClosure

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.AnchoredEntry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def afterPrepare (p : State × State) : Option Bool :=
  (ChoiceHelly.Anchored.finish p.2).orElse fun _ =>
    (MatchingRefutationStore.follow p.2).orElse fun _ => Absorption.follow p.1

def follow (s : State) : Option Bool :=
  (ChoiceHelly.Anchored.finish s).orElse fun _ => afterPrepare (s,Factored.prepare s)

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

attribute [local irreducible] Factored.prepare Absorption.follow MatchingRefutationStore.follow
  ChoiceHelly.Anchored.finish in
theorem after_prepare_exact {s p : State} (unique : Unique s) (prepared : Unique p)
    (equiv : Model p ↔ Model s) {b : Bool} (hit : afterPrepare (s,p) = some b) : b = true ↔ ¬ Model s := by
  cases simplify : ChoiceHelly.Anchored.finish p with
  | some bit =>
    have eq : bit = b := by simpa only [afterPrepare,simplify,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ (ChoiceHelly.Anchored.finish_exact prepared simplify).trans (not_congr equiv)
  | none =>
    cases solve : MatchingRefutationStore.follow p with
    | some bit =>
      have eq : bit = b := by simpa only [afterPrepare,simplify,solve,Option.orElse_none,Option.orElse_some,
        Option.some.injEq] using hit
      exact eq ▸ (MatchingRefutationStore.follow_exact prepared solve).trans (not_congr equiv)
    | none => exact Absorption.follow_exact unique (by simpa only [afterPrepare,simplify,solve,Option.orElse_none] using hit)

attribute [local irreducible] Factored.prepare ChoiceHelly.Anchored.finish in
theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  cases first : ChoiceHelly.Anchored.finish s with
  | some bit =>
    have eq : bit = b := by simpa only [follow,first,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ ChoiceHelly.Anchored.finish_exact unique first
  | none =>
    obtain ⟨newUnique,law⟩ := Factored.prepare_exact unique
    exact after_prepare_exact unique newUnique law (by simpa only [follow,first,Option.orElse_none] using hit)

theorem run_exact {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : Clause Nat} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped ns rows) {b : Bool}
    (hit : run (BinaryAffine.summary base ns) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base ns
  by_cases blocked : BinaryAffine.blocked table [] = true
  · apply Factored.run_exact width scope
    have bit : some true = some b := by
      change (if BinaryAffine.blocked table [] then some true else follow (start table rows)) = some b at hit
      simpa only [blocked,ite_true] using hit
    change Factored.run table rows = some b
    simpa only [Factored.run,blocked,ite_true] using bit
  · have yes := ChoicePath.unblocked_iff width (names := ns) (pins := []) (by simp)
    obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blocked)
    have done : follow (start table rows) = some b := by
      change (if BinaryAffine.blocked table [] then some true else follow (start table rows)) = some b at hit
      rwa [ite_eq_right blocked] at hit
    exact (follow_exact (start_unique table rows) done).trans (not_congr (start_exact width ⟨a,core⟩ scope))

private abbrev B := encBool
private abbrev C := encCNF
private abbrev S := encPair (encList (encPair BatchBinary.encRow encUnary))
  (encList (encPair (encPair encUnary BatchBinary.encLit) (encPair encUnary BatchBinary.encLit)))
private abbrev O := encOption B

attribute [local irreducible] ComputableInPolyTime

theorem or_else_poly {α : Type} {E : α ↪ List Bool} {f g : α → Option Bool}
    (first : ComputableInPolyTime f E O) (fallback : ComputableInPolyTime g E O) :
    ComputableInPolyTime (fun a => (f a).orElse fun _ => g a) E O := by
  have output := optionElimWithInput (body := fun (_ : α) b => some b)
    first fallback ((optionSome B).comp (snd E B))
  apply output.of_enc_eq
  intro a
  cases f a <;> simp

theorem after_prepare_poly : ComputableInPolyTime afterPrepare (encPair S S) O := by
  let p := snd S S
  exact or_else_poly (ChoiceHelly.Anchored.finish_poly.comp p)
    (or_else_poly (MatchingRefutationStore.follow_poly.comp p) (Absorption.follow_poly.comp (fst S S)))

theorem follow_poly : ComputableInPolyTime follow S O :=
  or_else_poly ChoiceHelly.Anchored.finish_poly (after_prepare_poly.comp (id'.prod Factored.prepare_poly))

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2) (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := BatchBinary.encRow) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.AnchoredEntry

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialAnchored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.AnchoredEntry (run run_exact run_poly)

def probe := Functional.probeUsing run

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := run) run_exact done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := run) run_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialAnchored
