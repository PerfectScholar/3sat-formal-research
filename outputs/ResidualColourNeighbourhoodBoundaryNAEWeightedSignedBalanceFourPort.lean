import ResidualNAEQuadraticSignedBalanceFourPortFixed
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceBoundaryProjection

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFourPort

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.Trace
open ParityCore.SignedClique.BalanceExchange
open ParityCore.SignedClique.Constraint (Models)
open SignedBalanceBoundaryProjection (Cfg)
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Rule := Feedback.State→Option Bool

def Sound (run : Rule) : Prop :=
  ∀ s b,run s=some b→ (b=true↔∃ a,Feedback.Models s a)

def probe (run : Rule) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  match run (c.1,c.2.2) with
  | none => none
  | some false => some false
  | some true => if c.2.1.isEmpty && (ParitySaturation.wide f).isEmpty then some true else none

theorem probe_exact (run : Rule) (correct : Sound run) (f : WeightedFormula) (c : Cfg) (b : Bool)
    (hit : probe run f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : run (c.1,c.2.2) with
  | none => simp [probe,h] at hit
  | some v =>
    have pure := correct (c.1,c.2.2) v h
    cases v with
    | false =>
      have bf : b=false := by simpa [probe,h] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,fit,_⟩
      exact Bool.false_ne_true (pure.mpr ⟨a,fit.1,fit.2.2⟩)
    | true =>
      by_cases clear : c.2.1.isEmpty && (ParitySaturation.wide f).isEmpty
      · have bt : b=true := by simpa [probe,h,clear] using hit.symm
        subst b
        obtain ⟨a,base,bal⟩ := pure.mp rfl
        have ed := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp clear).1
        have ew := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp clear).2
        exact ⟨fun _=>⟨a,⟨base,by simp [HoldsDomains,ed],bal⟩,by simp [cost,ew]⟩,fun _=>rfl⟩
      · simp [probe,h,clear] at hit

def afterAugment (run : Rule) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  match SignedBalanceModFourFeedback.augment c with
  | none => some false
  | some out => if out==c then none else probe run f out

theorem after_exact (run : Rule) (correct : Sound run) (f : WeightedFormula) (c : Cfg) (b : Bool)
    (hit : afterAugment run f c=some b) :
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
    by_cases same : out==c
    · simp [afterAugment,h,same] at hit
    · rw [probe_exact run correct f out b (by simpa [afterAugment,h,same] using hit)]
      apply exists_congr
      intro a
      exact and_congr (by simpa [h,SignedBalanceFeedback.optionModels] using SignedBalanceModFourFeedback.augment_exact c a) Iff.rfl

def solveConfig (run : Rule) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  (probe run f c).orElse fun _=>afterAugment run f c

theorem solve_config_exact (run : Rule) (correct : Sound run) (f : WeightedFormula) (c : Cfg) (b : Bool)
    (hit : solveConfig run f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : probe run f c with
  | none => exact after_exact run correct f c b (by simpa [solveConfig,h] using hit)
  | some v => exact probe_exact run correct f c b (by simpa [solveConfig,h] using hit)

def inspect (run : Rule) (f : WeightedFormula) (t : Int) : Option Bool :=
  if 2*t=SignedCliqueAccount.scaledLower f then solveConfig run f (SignedCliqueConstraint.prepare f) else none

theorem inspect_exact (run : Rule) (correct : Sound run) (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : inspect run f t=some b) : b=true↔FeasibleAt f t := by
  by_cases eq : 2*t=SignedCliqueAccount.scaledLower f
  · exact (solve_config_exact run correct f _ b (by simpa [inspect,eq] using hit)).trans
      (SignedCliqueConstraint.saturation_exact f t g eq).symm
  · simp [inspect,eq] at hit

def lift (k : Nat) (run : Rule) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    (inspect run (MassClosure.start f) t).orElse fun _=>
      (inspect run (SignedCliqueClosure.core f t) t).orElse fun _=>SignedBalanceBoundaryProjection.solve k f t
  else none

theorem lift_exact (k : Nat) (run : Rule) (correct : Sound run) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : lift k run f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases early : inspect run (MassClosure.start f) t with
    | some c =>
      have eq : FeasibleAt (MassClosure.start f) t↔FeasibleAt f t := by
        simpa only [MassClosure.start,ok,ite_true] using MassClosure.normalize_exact f t
      exact (inspect_exact run correct _ _ (MassClosure.start_good f) _ (by simpa [lift,ok,early] using hit)).trans eq
    | none =>
      cases later : inspect run (SignedCliqueClosure.core f t) t with
      | none => exact SignedBalanceBoundaryProjection.solve_exact k _ _ _ (by simpa [lift,ok,early,later] using hit)
      | some c =>
        have answer : inspect run (SignedCliqueClosure.core f t) t=some b := by simpa [lift,ok,early,later] using hit
        have good := MassClosure.rounds_good SignedCliqueClosure.next_spec f t (Opposed.positions f)
        exact (inspect_exact run correct _ _ good _ answer).trans (SignedCliqueClosure.core_exact f t ok)
  · simp [lift,ok] at hit

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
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

theorem probe_poly (run : Rule) (native : ComputableInPolyTime run F O) :
    ComputableInPolyTime (fun p : WeightedFormula×Cfg=>probe run p.1 p.2) J O := by
  let c := snd Ws C
  let state := c.fst'.prod c.snd'.snd'
  let check := native.comp state
  let src := fst J B
  let domain := (listIsEmpty' ParityCore.Trace.encDomain).comp src.snd'.snd'.fst'
  let wide := (listIsEmpty' (encPair (encClause N) I)).comp (ParitySaturation.wide_poly.comp src.fst')
  let clear := bool_and' domain wide
  let found := (snd J B).ite (clear.ite (const (encOut:=O) (some true)) (const none)) (const (some false))
  refine (optionElimWithInput (body:=fun (p : WeightedFormula×Cfg) b=>
    if b then (if p.2.2.1.isEmpty && (ParitySaturation.wide p.1).isEmpty then some true else none) else some false)
    check (const (encOut:=O) none) found).of_enc_eq ?_
  intro p
  cases h : run (p.2.1,p.2.2.2) with
  | none => simp [probe,h]
  | some b => cases b <;> simp [probe,h]

attribute [local irreducible] probe SignedBalanceModFourFeedback.augment in
theorem after_poly (run : Rule) (native : ComputableInPolyTime run F O) :
    ComputableInPolyTime (fun p : WeightedFormula×Cfg=>afterAugment run p.1 p.2) J O := by
  let ctx := fst J C
  let out := snd J C
  let next := (probe_poly run native).comp (ctx.fst'.prod out)
  let body := (beq out ctx.snd').ite (const (encOut:=O) none) next
  refine (optionElimWithInput (body:=fun (p : WeightedFormula×Cfg) out=>
    if out==p.2 then none else probe run p.1 out) (SignedBalanceModFourFeedback.augment_poly.comp (snd Ws C))
    (const (encOut:=O) (some false)) body).of_enc_eq ?_
  intro p
  cases h : SignedBalanceModFourFeedback.augment p.2 <;> simp [afterAugment,h]

theorem solve_config_poly (run : Rule) (native : ComputableInPolyTime run F O) :
    ComputableInPolyTime (fun p : WeightedFormula×Cfg=>solveConfig run p.1 p.2) J O :=
  or_else_poly (probe_poly run native) (after_poly run native)

theorem inspect_poly (run : Rule) (native : ComputableInPolyTime run F O) :
    ComputableInPolyTime (fun p : WeightedFormula×Int=>inspect run p.1 p.2) X O := by
  refine ((beq (intBin_mul' (const 2) (snd Ws I)) (SignedCliqueAccount.lower_poly.comp (fst Ws I))).ite
    ((solve_config_poly run native).comp ((fst Ws I).prod (SignedCliqueConstraint.prepare_poly.comp (fst Ws I)))) (const none)).of_enc_eq ?_
  intro p
  simp [inspect,Function.comp_apply]

theorem lift_poly (k : Nat) (run : Rule) (native : ComputableInPolyTime run F O) :
    ComputableInPolyTime (fun p : WeightedFormula×Int=>lift k run p.1 p.2) X O := by
  let early := (inspect_poly run native).comp ((MassClosure.start_poly.comp (fst Ws I)).prod (snd Ws I))
  let later := (inspect_poly run native).comp (SignedCliqueClosure.core_poly.prod (snd Ws I))
  let fallback := or_else_poly later (SignedBalanceBoundaryProjection.solve_poly k)
  exact (valid_poly.comp (fst Ws I)).ite (or_else_poly early fallback) (const none)

def solve (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  lift k (FourPortProjection.Search.Fixed.solve k) f t

theorem solve_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solve k f t=some b) : b=true↔FeasibleAt f t :=
  lift_exact k _ (FourPortProjection.Search.Fixed.solve_exact k) f t b hit

theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>solve k p.1 p.2) X O :=
  lift_poly k _ (FourPortProjection.Search.Fixed.solve_poly k)

#print axioms probe_exact
#print axioms lift_exact
#print axioms lift_poly
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFourPort
