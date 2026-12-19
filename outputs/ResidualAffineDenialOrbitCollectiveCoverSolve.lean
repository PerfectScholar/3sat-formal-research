import ResidualAffineDenialOrbitProjectionFeedbackNative
import ResidualAffineDenialOrbitKeyCoverSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (encSystem)
open AffineCoverLeaf (Query SAT)
open AffineComplement (Survives)
open PeriodQuotient (Good)

set_option maxRecDepth 22000
set_option maxHeartbeats 4600000
attribute [local irreducible] ComputableInPolyTime

def close (q : Query) : Query := PeriodQuotient.Reclassify.closeUsing shrink q

def run (q : Query) : Option Bool := PeriodQuotient.Reclassify.runUsing shrink q

def matrixRun (q : Query) : Option Bool := PeriodQuotient.Reclassify.runUsing (shrinkUsing false) q

def matrixFinish (q : Query) : Option Bool := (matrixRun q).orElse fun _ => KeyCover.finish q

def affineRun (q : Query) : Option Bool := PeriodQuotient.Reclassify.runUsing (shrinkUsing true) q

def affineFinish (q : Query) : Option Bool := (affineRun q).orElse fun _ => matrixFinish q

def feedbackRun (q : Query) : Option Bool := PeriodQuotient.Reclassify.runUsing (shrinkWith feedbackCheck) q

def feedbackFinish (q : Query) : Option Bool := (feedbackRun q).orElse fun _ => affineFinish q

def partialFinish (q : Query) : Option Bool := (run q).orElse fun _ => feedbackFinish q

def pairCheck (p : AffineComplement.Feedback.Input) : Bool :=
  partialCheck p || AffineComplement.PairHull.refutes p

theorem pairCheck_sound : Sound pairCheck := by
  intro p size shape tested a base
  rcases Bool.or_eq_true_iff.mp tested with earlier | learned
  · exact partialCheck_sound p size shape earlier a base
  · exact AffineComplement.PairHull.refutes_sound shape learned base

def pairRun (q : Query) : Option Bool := PeriodQuotient.Reclassify.runUsing (shrinkWith pairCheck) q

def pairFinish (q : Query) : Option Bool := (partialFinish q).orElse fun _ => pairRun q

def closureInput (q : Query) : AffineComplement.Feedback.Input :=
  (AffineComplement.Feedback.bare q.1,OrderedOverlap.compileBanks q)

private theorem closureInput_good (q : Query) :
    ∀ t ∈ (closureInput q).2, Good t := by
  intro t ht
  obtain ⟨_,_,compiled⟩ := OrderedOverlap.compiled_from.mp ht
  obtain ⟨nd,_,width⟩ := Cells.compile_sparse compiled
  exact ⟨nd,width⟩

theorem closureInput_exact (q : Query) : Survives (closureInput q) ↔ SAT q := by
  simp only [Survives,closureInput,AffineComplement.PairHull.bare_conditioned,AffineCoverLeaf.SAT]
  apply exists_congr
  intro a
  apply and_congr_right
  intro fit
  have sameEvents := OrderedOverlap.banks_models (q := q) fit
  constructor
  · intro clear d hd hit
    obtain ⟨t,ht,found⟩ := sameEvents.mpr ⟨d,hd,hit⟩
    exact clear t ht found
  · intro clear t ht hit
    obtain ⟨d,hd,found⟩ := sameEvents.mp ⟨t,ht,hit⟩
    exact clear d hd found

def closureVerdict (p : AffineComplement.Feedback.Input) : Option Bool :=
  (AffineComplement.PairClosure.run p).orElse fun _ =>
    if AffineComplement.PairClosure.Projection.FeedbackLoop.rejects p then some false else none

def closureRun (q : Query) : Option Bool := closureVerdict (closureInput q)

def finish (q : Query) : Option Bool := (pairFinish q).orElse fun _ => closureRun q

theorem close_fixed (q : Query) : ¬ (shrink (close q)).2.length < (close q).2.length :=
  PeriodQuotient.Reclassify.closeUsing_fixed shrink q

theorem close_no_certified (q : Query) {t : Table} (ht : t ∈ OrderedOverlap.compileBanks (close q))
    {w : Word} (hw : w ∈ t.2) :
    test ((close q).1,OrderedOverlap.compileBanks (close q)) t w = false :=
  fixed_no_certified (close_fixed q) ht hw

theorem close_no_pair (q : Query) {t : Table} (ht : t ∈ OrderedOverlap.compileBanks (close q))
    {w : Word} (hw : w ∈ t.2) (live : XORSAT.Satisfiable (close q).1) :
    let witnesses := witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t
    ∀ (j i : Nat) (hj : j < witnesses.length) (hi : i < j),
      ¬ ∀ a : Assignment, (conditioned (((close q).1,t.1),w)).Holds a →
        signature witnesses[j].1 a ∈ witnesses[j].2 ∨ signature witnesses[i].1 a ∈ witnesses[i].2 := by
  dsimp only []
  intro j i hj hi complete
  obtain ⟨size,fit⟩ := (OrderedOverlap.bank_shape live ht).2 w hw
  have data := certified_properties (p := (((close q).1,t.1),w)) size fit
    (ts := witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t)
    (fun _ h => PeriodQuotient.table_words (List.mem_filter.mp h).1)
  have passes : test ((close q).1,OrderedOverlap.compileBanks (close q)) t w = true :=
    Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inr
      (Bool.or_eq_true_iff.mpr (Or.inr (data.2 j i hj hi complete))))))
  exact Bool.false_ne_true ((close_no_certified q ht hw).symm.trans passes)

theorem close_no_affine_refutation (q : Query) {t : Table} (ht : t ∈ OrderedOverlap.compileBanks (close q))
    {w : Word} (hw : w ∈ t.2) :
    AffineComplement.refutes ((((close q).1,t.1),w),
      witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t) = false := by
  cases verdict : AffineComplement.refutes ((((close q).1,t.1),w),
      witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t) with
  | false => rfl
  | true =>
    have yes : test ((close q).1,OrderedOverlap.compileBanks (close q)) t w = true :=
      Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inr
        (Bool.or_eq_true_iff.mpr (Or.inl verdict)))))
    exact ((close_no_certified q ht hw).symm.trans yes |> Bool.false_ne_true).elim

theorem close_no_feedback_refutation (q : Query) {t : Table} (ht : t ∈ OrderedOverlap.compileBanks (close q))
    {w : Word} (hw : w ∈ t.2) :
    AffineComplement.Feedback.refutes ((((close q).1,t.1),w),
      witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t) = false := by
  cases verdict : AffineComplement.Feedback.refutes ((((close q).1,t.1),w),
      witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t) with
  | false => rfl
  | true =>
    have yes : test ((close q).1,OrderedOverlap.compileBanks (close q)) t w = true :=
      Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inl verdict)))
    exact (Bool.false_ne_true ((close_no_certified q ht hw).symm.trans yes)).elim

theorem close_no_partial_refutation (q : Query) {t : Table} (ht : t ∈ OrderedOverlap.compileBanks (close q))
    {w : Word} (hw : w ∈ t.2) :
    AffineComplement.Partial.refutes ((((close q).1,t.1),w),
      witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t) = false := by
  cases verdict : AffineComplement.Partial.refutes ((((close q).1,t.1),w),
      witnesses ((close q).1,OrderedOverlap.compileBanks (close q)) t) with
  | false => rfl
  | true =>
    have yes : test ((close q).1,OrderedOverlap.compileBanks (close q)) t w = true :=
      Bool.or_eq_true_iff.mpr (Or.inl verdict)
    exact (Bool.false_ne_true ((close_no_certified q ht hw).symm.trans yes)).elim

private theorem earlier_fixed (q : Query) : ¬ (KeyCover.shrink (close q)).2.length < (close q).2.length := by
  intro gain
  cases found : search ((close q).1,OrderedOverlap.compileBanks (close q)) with
  | none => exact close_fixed q (by simpa only [shrinkWith,found] using gain)
  | some ts => exact close_fixed q (shrink_after_cut found)

theorem close_no_cross_cover (q : Query) {t u : Table}
    (ht : t ∈ OrderedOverlap.compileBanks (close q)) (hu : u ∈ OrderedOverlap.compileBanks (close q))
    (distinct : t ≠ u) {w : Word} (hw : w ∈ t.2) (live : XORSAT.Satisfiable (close q).1) :
    ¬ ∀ a : Assignment, (close q).1.Holds a → signature t.1 a = w → signature u.1 a ∈ u.2 :=
  KeyCover.fixed_no_cross_cover (earlier_fixed q) ht hu distinct hw live

theorem close_no_period (q : Query) {t : Table} (ht : t ∈ OrderedOverlap.compileBanks (close q))
    (nonempty : t.2 ≠ []) {v : Word} :
    ¬ PeriodQuotient.Period t.1.length t.2 v :=
  KeyCover.fixed_no_period (earlier_fixed q) ht nonempty

theorem close_exact (q : Query) : SAT (close q) ↔ SAT q :=
  PeriodQuotient.Reclassify.closeUsing_exact shrink_sat (fun _ _ => shrink_scope) q

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q :=
  PeriodQuotient.Reclassify.runUsing_exact shrink_sat (fun _ _ => shrink_scope) hit

theorem matrixRun_exact {q : Query} {b : Bool} (hit : matrixRun q = some b) : b = true ↔ SAT q :=
  PeriodQuotient.Reclassify.runUsing_exact (shrinkUsing_sat false)
    (fun _ _ => shrinkUsing_scope (useAffine := false)) hit

theorem matrixFinish_exact {q : Query} {b : Bool} (hit : matrixFinish q = some b) : b = true ↔ SAT q := by
  cases h : matrixRun q with
  | none => exact KeyCover.finish_exact (by simpa [matrixFinish,h] using hit)
  | some k => exact matrixRun_exact (h.trans (by simpa [matrixFinish,h] using hit))

theorem affineRun_exact {q : Query} {b : Bool} (hit : affineRun q = some b) : b = true ↔ SAT q :=
  PeriodQuotient.Reclassify.runUsing_exact (shrinkUsing_sat true)
    (fun _ _ => shrinkUsing_scope (useAffine := true)) hit

theorem affineFinish_exact {q : Query} {b : Bool} (hit : affineFinish q = some b) : b = true ↔ SAT q := by
  cases h : affineRun q with
  | none => exact matrixFinish_exact (by simpa [affineFinish,h] using hit)
  | some k => exact affineRun_exact (h.trans (by simpa [affineFinish,h] using hit))

theorem feedbackRun_exact {q : Query} {b : Bool} (hit : feedbackRun q = some b) : b = true ↔ SAT q :=
  PeriodQuotient.Reclassify.runUsing_exact (shrinkWith_sat feedbackCheck_sound)
    (fun _ _ => shrinkWith_scope (verify := feedbackCheck)) hit

theorem feedbackFinish_exact {q : Query} {b : Bool} (hit : feedbackFinish q = some b) : b = true ↔ SAT q := by
  cases h : feedbackRun q with
  | none => exact affineFinish_exact (by simpa [feedbackFinish,h] using hit)
  | some k => exact feedbackRun_exact (h.trans (by simpa [feedbackFinish,h] using hit))

theorem partialFinish_exact {q : Query} {b : Bool} (hit : partialFinish q = some b) : b = true ↔ SAT q := by
  cases h : run q with
  | none => exact feedbackFinish_exact (by simpa [partialFinish,h] using hit)
  | some k => exact run_exact (h.trans (by simpa [partialFinish,h] using hit))

theorem pairRun_exact {q : Query} {b : Bool} (hit : pairRun q = some b) : b = true ↔ SAT q :=
  PeriodQuotient.Reclassify.runUsing_exact (shrinkWith_sat pairCheck_sound)
    (fun _ _ => shrinkWith_scope (verify := pairCheck)) hit

theorem pairFinish_exact {q : Query} {b : Bool} (hit : pairFinish q = some b) : b = true ↔ SAT q := by
  cases h : partialFinish q with
  | none => exact pairRun_exact (by simpa [pairFinish,h] using hit)
  | some k => exact partialFinish_exact (h.trans (by simpa [pairFinish,h] using hit))

theorem closureRun_exact {q : Query} {b : Bool} (hit : closureRun q = some b) : b = true ↔ SAT q := by
  let p := closureInput q
  have good := closureInput_good q
  cases direct : AffineComplement.PairClosure.run p with
  | some answer =>
    have same : answer = b := Option.some.inj (by simpa [closureRun,closureVerdict,p,direct] using hit)
    subst b
    exact (AffineComplement.PairClosure.run_exact good direct).trans (closureInput_exact q)
  | none =>
    cases split : AffineComplement.PairClosure.Projection.FeedbackLoop.rejects p with
    | false => simp [closureRun,closureVerdict,p,direct,split] at hit
    | true =>
      have same : false = b := Option.some.inj (by simpa [closureRun,closureVerdict,p,direct,split] using hit)
      subst b
      rw [← closureInput_exact q]
      refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
      exact fun sat => (AffineComplement.PairClosure.Projection.FeedbackLoop.rejects_sound good split sat).elim

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  cases h : pairFinish q with
  | none => exact closureRun_exact (by simpa [finish,h] using hit)
  | some k => exact pairFinish_exact (h.trans (by simpa [finish,h] using hit))

theorem finish_retains_pair {q : Query} {b : Bool}
    (old : pairFinish q = some b) : finish q = some b := by simp [finish,old]

theorem finish_retains_partial {q : Query} {b : Bool}
    (old : partialFinish q = some b) : finish q = some b := by
  simp [finish,pairFinish,old]

theorem finish_retains_feedback {q : Query} {b : Bool}
    (old : feedbackFinish q = some b) : finish q = some b := by
  apply finish_retains_partial
  cases h : run q with
  | none => simpa [partialFinish,h] using old
  | some k =>
    have same : k = b := Bool.eq_iff_iff.mpr ((run_exact h).trans (feedbackFinish_exact old).symm)
    simp [partialFinish,h,same]

theorem finish_retains_affine {q : Query} {b : Bool}
    (old : affineFinish q = some b) : finish q = some b := by
  apply finish_retains_feedback
  cases h : feedbackRun q with
  | none => simpa [feedbackFinish,h] using old
  | some k =>
    have same : k = b := Bool.eq_iff_iff.mpr ((feedbackRun_exact h).trans (affineFinish_exact old).symm)
    simp [feedbackFinish,h,same]

theorem finish_retains_matrix {q : Query} {b : Bool}
    (old : matrixFinish q = some b) : finish q = some b := by
  apply finish_retains_affine
  cases h : affineRun q with
  | none => simpa [affineFinish,h] using old
  | some k =>
    have same : k = b := Bool.eq_iff_iff.mpr ((affineRun_exact h).trans (matrixFinish_exact old).symm)
    simp [affineFinish,h,same]

theorem finish_retains {q : Query} {b : Bool}
    (old : KeyCover.finish q = some b) : finish q = some b := by
  apply finish_retains_matrix
  cases h : matrixRun q with
  | none => simpa [matrixFinish,h] using old
  | some k =>
    have same : k = b := Bool.eq_iff_iff.mpr ((matrixRun_exact h).trans (KeyCover.finish_exact old).symm)
    simp [matrixFinish,h,same]

private abbrev Q := encPair encSystem (encList encSystem)
private abbrev B := encBool
private abbrev O := encOption B

theorem shrink_poly : ComputableInPolyTime shrink Q Q :=
  shrinkWith_poly (bool_or' AffineComplement.Partial.refutes_poly
    (bool_or' AffineComplement.Feedback.refutes_poly (checkUsing_poly true)))

theorem close_poly : ComputableInPolyTime close Q Q :=
  PeriodQuotient.Reclassify.closeUsing_poly shrink_poly (fun _ => rfl) (fun _ _ => shrink_width)

theorem run_poly : ComputableInPolyTime run Q O :=
  PeriodQuotient.Reclassify.runUsing_poly shrink_poly (fun _ => rfl) (fun _ _ => shrink_width)

theorem matrixRun_poly : ComputableInPolyTime matrixRun Q O :=
  PeriodQuotient.Reclassify.runUsing_poly (shrinkUsing_poly false) (fun _ => rfl)
    (fun _ _ => shrinkUsing_width (useAffine := false))

attribute [local irreducible] matrixRun KeyCover.finish in
theorem matrixFinish_poly : ComputableInPolyTime matrixFinish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) matrixRun_poly
    KeyCover.finish_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold matrixFinish; cases matrixRun q <;> rfl

theorem affineClosureRun_poly : ComputableInPolyTime affineRun Q O :=
  PeriodQuotient.Reclassify.runUsing_poly (shrinkUsing_poly true) (fun _ => rfl)
    (fun _ _ => shrinkUsing_width (useAffine := true))

attribute [local irreducible] affineRun matrixFinish in
theorem affineFinish_poly : ComputableInPolyTime affineFinish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) affineClosureRun_poly
    matrixFinish_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold affineFinish; cases affineRun q <;> rfl

theorem feedbackRun_poly : ComputableInPolyTime feedbackRun Q O :=
  PeriodQuotient.Reclassify.runUsing_poly
    (shrinkWith_poly (bool_or' AffineComplement.Feedback.refutes_poly (checkUsing_poly true))) (fun _ => rfl)
    (fun _ _ => shrinkWith_width (verify := feedbackCheck))

attribute [local irreducible] feedbackRun affineFinish in
theorem feedbackFinish_poly : ComputableInPolyTime feedbackFinish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) feedbackRun_poly
    affineFinish_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold feedbackFinish; cases feedbackRun q <;> rfl

attribute [local irreducible] run feedbackFinish in
theorem partialFinish_poly : ComputableInPolyTime partialFinish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) run_poly
    feedbackFinish_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold partialFinish; cases run q <;> rfl

theorem pairRun_poly : ComputableInPolyTime pairRun Q O := by
  let prior := bool_or' AffineComplement.Partial.refutes_poly
    (bool_or' AffineComplement.Feedback.refutes_poly (checkUsing_poly true))
  exact PeriodQuotient.Reclassify.runUsing_poly
    (shrinkWith_poly (bool_or' prior AffineComplement.PairHull.refutes_poly)) (fun _ => rfl)
    (fun _ _ => shrinkWith_width (verify := pairCheck))

attribute [local irreducible] partialFinish pairRun in
theorem pairFinish_poly : ComputableInPolyTime pairFinish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) partialFinish_poly
    pairRun_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold pairFinish; cases partialFinish q <;> rfl

private abbrev ClosureIn :=
  encPair (encPair (encPair encSystem encSystem) encBits) (encList (encPair encSystem (encList encBits)))

private theorem closureInput_poly : ComputableInPolyTime closureInput Q ClosureIn :=
  (AffineComplement.Feedback.bare_poly.comp (fst encSystem (encList encSystem))).prod OrderedOverlap.compileBanks_poly

attribute [local irreducible] AffineComplement.PairClosure.run AffineComplement.PairClosure.Projection.FeedbackLoop.rejects in
theorem closureVerdict_poly : ComputableInPolyTime closureVerdict ClosureIn O := by
  let split := AffineComplement.PairClosure.Projection.FeedbackLoop.rejects_poly.ite (const (encOut := O) (some false)) (const (encOut := O) none)
  let out := optionElimWithInput (body := fun (_ : AffineComplement.Feedback.Input) b => some b)
    AffineComplement.PairClosure.run_poly split ((optionSome B).comp (snd ClosureIn B))
  exact out.of_enc_eq fun p => by unfold closureVerdict; cases AffineComplement.PairClosure.run p <;> rfl

theorem closureRun_poly : ComputableInPolyTime closureRun Q O := closureVerdict_poly.comp closureInput_poly

attribute [local irreducible] pairFinish closureRun in
theorem finish_poly : ComputableInPolyTime finish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) pairFinish_poly
    closureRun_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold finish; cases pairFinish q <;> rfl

#print axioms close_no_certified
#print axioms close_no_affine_refutation
#print axioms close_no_feedback_refutation
#print axioms close_no_partial_refutation
#print axioms close_no_pair
#print axioms close_no_cross_cover
#print axioms close_no_period
#print axioms close_exact
#print axioms pairCheck_sound
#print axioms pairRun_exact
#print axioms pairRun_poly
#print axioms closureInput_exact
#print axioms closureRun_exact
#print axioms closureRun_poly
#print axioms finish_exact
#print axioms finish_retains_pair
#print axioms finish_retains_partial
#print axioms finish_retains
#print axioms finish_retains_matrix
#print axioms finish_retains_affine
#print axioms finish_retains_feedback
#print axioms feedbackFinish_poly
#print axioms affineFinish_poly
#print axioms matrixFinish_poly
#print axioms close_poly
#print axioms finish_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover
