import ResidualNAEQuadraticSignedBalanceBoundaryProjectionClosureNative
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceArticulation

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceBoundaryProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.Trace
open ParityCore.SignedClique.BalanceExchange
open ParityCore.SignedClique.Constraint (Models)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Cfg := ParityCore.SignedClique.Constraint.Config

/-- A balance refutation is valid for the full configuration. A positive
answer is used only after all other constraints have been discharged. -/
def probeNew (k : Nat) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  match BoundaryProjection.Closure.solve k (c.1,c.2.2) with
  | none => none
  | some false => some false
  | some true => if c.2.1.isEmpty && (ParitySaturation.wide f).isEmpty then some true else none

theorem probe_new_exact (k : Nat) (f : WeightedFormula) (c : Cfg) (b : Bool)
    (hit : probeNew k f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : BoundaryProjection.Closure.solve k (c.1,c.2.2) with
  | none => simp [probeNew,h] at hit
  | some v =>
    have pure := BoundaryProjection.Closure.solve_exact k (c.1,c.2.2) v h
    cases v with
    | false =>
      have bf : b=false := by simpa [probeNew,h] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,fit,_⟩
      exact Bool.false_ne_true (pure.mpr ⟨a,fit.1,fit.2.2⟩)
    | true =>
      by_cases clear : c.2.1.isEmpty && (ParitySaturation.wide f).isEmpty
      · have bt : b=true := by simpa [probeNew,h,clear] using hit.symm
        subst b
        obtain ⟨a,base,bal⟩ := pure.mp rfl
        have ed := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp clear).1
        have ew := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp clear).2
        exact ⟨fun _=>⟨a,⟨base,by simp [HoldsDomains,ed],bal⟩,by simp [cost,ew]⟩,fun _=>rfl⟩
      · simp [probeNew,h,clear] at hit

def probe (k : Nat) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  (probeNew k f c).orElse fun _=>SignedBalanceArticulation.probe k f c

theorem probe_exact (k : Nat) (f : WeightedFormula) (c : Cfg) (b : Bool)
    (hit : probe k f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : probeNew k f c with
  | none => exact SignedBalanceArticulation.probe_exact k f c b (by simpa [probe,h] using hit)
  | some v => exact probe_new_exact k f c b (by simpa [probe,h] using hit)
def finish (k : Nat) (f : WeightedFormula) (c out : Cfg) : Option Bool :=
  if out==c then SignedBalanceFeedback.solveConfig k f out
  else (probe k f out).orElse fun _=>SignedBalanceFeedback.solveConfig k f out

theorem finish_exact (k : Nat) (f : WeightedFormula) (c out : Cfg) (g : Good f) (b : Bool)
    (hit : finish k f c out=some b) :
    b=true↔∃ a,Models out a ∧ cost (ParitySaturation.wide f) a=0 := by
  by_cases same : out==c
  · exact SignedBalanceFeedback.solve_config_exact k f out g b (by simpa [finish,same] using hit)
  · cases h : probe k f out with
    | none => exact SignedBalanceFeedback.solve_config_exact k f out g b (by simpa [finish,same,h] using hit)
    | some v => exact probe_exact k f out b (by simpa [finish,same,h] using hit)

def afterAugment (k : Nat) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  match SignedBalanceModFourFeedback.augment c with
  | none => some false
  | some out => finish k f c out

theorem after_exact (k : Nat) (f : WeightedFormula) (c : Cfg) (g : Good f) (b : Bool)
    (hit : afterAugment k f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : SignedBalanceModFourFeedback.augment c with
  | none =>
    have bf : b=false := by simpa [afterAugment,h] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,fit,_⟩
    have no := (SignedBalanceModFourFeedback.augment_exact c a).mpr fit
    simp [h,SignedBalanceFeedback.optionModels] at no
  | some out =>
    rw [finish_exact k f c out g b (by simpa [afterAugment,h] using hit)]
    apply exists_congr
    intro a
    exact and_congr (by simpa [h,SignedBalanceFeedback.optionModels] using SignedBalanceModFourFeedback.augment_exact c a) Iff.rfl

def solveConfig (k : Nat) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  (probe k f c).orElse fun _=>afterAugment k f c

theorem solve_config_exact (k : Nat) (f : WeightedFormula) (c : Cfg) (g : Good f) (b : Bool)
    (hit : solveConfig k f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : probe k f c with
  | none => exact after_exact k f c g b (by simpa [solveConfig,h] using hit)
  | some v => exact probe_exact k f c b (by simpa [solveConfig,h] using hit)


def inspect (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if 2*t=SignedCliqueAccount.scaledLower f then solveConfig k f (SignedCliqueConstraint.prepare f) else none

theorem inspect_exact (k : Nat) (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : inspect k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases eq : 2*t=SignedCliqueAccount.scaledLower f
  · exact (solve_config_exact k f _ g b (by simpa [inspect,eq] using hit)).trans
      (SignedCliqueConstraint.saturation_exact f t g eq).symm
  · simp [inspect,eq] at hit

def solve (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    (inspect k (MassClosure.start f) t).orElse fun _=>
      (inspect k (SignedCliqueClosure.core f t) t).orElse fun _=>SignedBalanceArticulation.solve k f t
  else none

theorem solve_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solve k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases early : inspect k (MassClosure.start f) t with
    | some c =>
      have eq : FeasibleAt (MassClosure.start f) t↔FeasibleAt f t := by
        simpa only [MassClosure.start,ok,ite_true] using MassClosure.normalize_exact f t
      exact (inspect_exact k _ _ (MassClosure.start_good f) _ (by simpa [solve,ok,early] using hit)).trans eq
    | none =>
      cases later : inspect k (SignedCliqueClosure.core f t) t with
      | none => exact SignedBalanceArticulation.solve_exact k _ _ _ (by simpa [solve,ok,early,later] using hit)
      | some c =>
        have answer : inspect k (SignedCliqueClosure.core f t) t=some b := by simpa [solve,ok,early,later] using hit
        have good := MassClosure.rounds_good SignedCliqueClosure.next_spec f t (Opposed.positions f)
        exact (inspect_exact k _ _ good _ answer).trans (SignedCliqueClosure.core_exact f t ok)
  · simp [solve,ok] at hit

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Ps := ParityCore.encPins
private abbrev Ds := ParityCore.Trace.encDomains
private abbrev Bs := ParityCore.SignedClique.Constraint.encBalances
private abbrev C := ParityCore.SignedClique.Constraint.encConfig
private abbrev F := Feedback.encState
private abbrev Ws := encList (encPair (encClause N) I)
private abbrev X := encPair Ws I
private abbrev O := encOption B
private abbrev J := encPair Ws C

private theorem or_else_poly {U : Type} {enc : U ↪ List Bool} {a b : U→Option Bool}
    (left : ComputableInPolyTime a enc O) (right : ComputableInPolyTime b enc O) :
    ComputableInPolyTime (fun p=>(a p).orElse fun _=>b p) enc O := by
  refine (optionElimWithInput (body:=fun (_ : U) v=>some v) left right
    ((optionSome B).comp (snd enc B))).of_enc_eq ?_
  intro p
  cases a p <;> rfl

attribute [local irreducible] BoundaryProjection.Closure.solve in
theorem probe_new_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Cfg=>probeNew k p.1 p.2) J O := by
  let c := snd Ws C
  let state := c.fst'.prod c.snd'.snd'
  let check := (BoundaryProjection.Closure.solve_poly k).comp state
  let src := fst J B
  let domain := (listIsEmpty' ParityCore.Trace.encDomain).comp src.snd'.snd'.fst'
  let wide := (listIsEmpty' (encPair (encClause N) I)).comp (ParitySaturation.wide_poly.comp src.fst')
  let clear := bool_and' domain wide
  let found := (snd J B).ite (clear.ite (const (encOut:=O) (some true)) (const none)) (const (some false))
  refine (optionElimWithInput (body:=fun (p : WeightedFormula×Cfg) b=>
      if b then (if p.2.2.1.isEmpty && (ParitySaturation.wide p.1).isEmpty then some true else none) else some false)
    check (const (encOut:=O) none) found).of_enc_eq ?_
  intro p
  cases h : BoundaryProjection.Closure.solve k (p.2.1,p.2.2.2) with
  | none => simp [probeNew,h]
  | some b => cases b <;> simp [probeNew,h]

theorem probe_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Cfg=>probe k p.1 p.2) J O :=
  or_else_poly (probe_new_poly k) (SignedBalanceArticulation.probe_poly k)
attribute [local irreducible] probe SignedBalanceFeedback.solveConfig in
theorem finish_poly (k : Nat) : ComputableInPolyTime
    (fun p : (WeightedFormula×Cfg)×Cfg=> finish k p.1.1 p.1.2 p.2) (encPair J C) O := by
  let old := fst J C
  let out := snd J C
  let args := old.fst'.prod out
  let fallback := (SignedBalanceFeedback.solve_config_poly k).comp args
  exact (beq out old.snd').ite fallback (or_else_poly ((probe_poly k).comp args) fallback)

attribute [local irreducible] finish SignedBalanceModFourFeedback.augment in
theorem after_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Cfg=>afterAugment k p.1 p.2) J O := by
  refine (optionElimWithInput (body:=fun (p : WeightedFormula×Cfg) out=>finish k p.1 p.2 out)
    (SignedBalanceModFourFeedback.augment_poly.comp (snd Ws C)) (const (encOut:=O) (some false))
    (finish_poly k)).of_enc_eq ?_
  intro p
  cases h : SignedBalanceModFourFeedback.augment p.2 <;> simp [afterAugment,h]

theorem solve_config_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Cfg=>solveConfig k p.1 p.2) J O :=
  or_else_poly (probe_poly k) (after_poly k)


theorem inspect_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>inspect k p.1 p.2) X O := by
  refine ((beq (intBin_mul' (const 2) (snd Ws I)) (SignedCliqueAccount.lower_poly.comp (fst Ws I))).ite
    ((solve_config_poly k).comp ((fst Ws I).prod (SignedCliqueConstraint.prepare_poly.comp (fst Ws I)))) (const none)).of_enc_eq ?_
  intro p
  simp [inspect,Function.comp_apply]

theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>solve k p.1 p.2) X O := by
  let early := (inspect_poly k).comp ((MassClosure.start_poly.comp (fst Ws I)).prod (snd Ws I))
  let later := (inspect_poly k).comp (SignedCliqueClosure.core_poly.prod (snd Ws I))
  let fallback := or_else_poly later (SignedBalanceArticulation.solve_poly k)
  exact (valid_poly.comp (fst Ws I)).ite (or_else_poly early fallback) (const none)

#print axioms probe_exact
#print axioms solve_config_exact
#print axioms solve_exact
#print axioms probe_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceBoundaryProjection