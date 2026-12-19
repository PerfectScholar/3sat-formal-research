import ResidualFourChoiceFeedbackLocalModels
import ResidualSharedBinaryProbeClosureBarrier
import ResidualBinaryBankScopedAffineNative

/-! Transfer an existing local-extension witness to the cached feedback
    engine, and use the verified affine probe at its actual fixed point. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure (pool)
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Barrier
  (LocalExtension Touches k33_local_extension)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback.Barrier
  (width_three_distinct)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine
  (probe probe_sound probe_poly)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Controls (k33_global_probe)

private theorem available_names {f : CNF Nat} {l : Literal Nat} (used : l ∈ f.flatten) :
    l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (List.mem_map_of_mem used)

private theorem denial_pool {f : CNF Nat} {p : Key} (used : p ∈ keys f) :
    denial p ∈ pool f := by
  have names := (keys_member f p).mp used
  apply (BinaryCoreSummary.catalog_spec _ _).mpr
  by_cases same : p.1 = p.2
  · simp [denial,same,opposite,available_names names.2.1]
  · simp [denial,same,opposite,available_names names.1,available_names names.2.1]

private theorem denial_false (p : Key) (a : Nat → Bool) :
    (denial p).eval a = false ↔ Fits a p := by
  classical
  rw [Bool.eq_false_iff]
  change ¬ ((denial p).eval a = true) ↔ Fits a p
  rw [denial_exact,not_not]

theorem transfer_local_extension {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (extend : LocalExtension f) : ∀ p ∈ keys f, LocalModel f [] p := by
  intro p used
  have possible : (cofactor [] p).Satisfiable := by
    change ∃ a : Nat → Bool, (cofactor [] p).eval a = true
    exact ⟨fun _ => false,by simp [cofactor,key_compatible used,CNF.restrict]⟩
  obtain ⟨b,_,fits⟩ := (cofactor_exact ..).mp possible
  obtain ⟨a,off,near⟩ := extend (denial p) (denial_pool used)
    ⟨b,(denial_false ..).mpr fits⟩
  apply (localModel_exact ..).mpr
  refine ⟨a,(denial_false ..).mp off,rfl,fun r hr known => ?_⟩
  apply near r hr
  rcases known with short | ⟨l,hl,same⟩
  · have len := (shape r hr).1
    omega
  · have one : opposite p.1 ∈ denial p := by unfold denial; split <;> simp
    have two : opposite p.2 ∈ denial p := by
      by_cases eq : p.1 = p.2 <;> simp [denial,eq]
    exact same.elim (fun left => ⟨l,hl,opposite p.1,one,left⟩)
      (fun right => ⟨l,hl,opposite p.2,two,right⟩)

theorem binary_declines_wide {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (nonempty : f ≠ []) : binary f = none := by
  have width : ∀ r ∈ f,r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have guard := (widthCheck_exact f).mpr width
  have base : (LocalBinary.start f).1 = [] := by
    simp only [LocalBinary.start]
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [LocalBinary.isBinary,(shape r hr).1]
  have wide : (LocalBinary.start f).2 = f := by
    simp only [LocalBinary.start]
    apply List.filter_eq_self.mpr
    intro r hr
    simp [LocalBinary.isBinary,(shape r hr).1]
  have neutral : TwoSAT.solve ([] : CNF Nat) = true := by decide
  simp [binary,guard,inspect,base,wide,neutral,List.isEmpty_iff,nonempty]

theorem fast_stalls_of_local_extension {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (extend : LocalExtension f) (unsat : ¬ f.Satisfiable) : fast f = none := by
  have width : ∀ r ∈ f,r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have guard := (widthCheck_exact f).mpr width
  have noFacts : close (prepare f) = [] :=
    (close_empty_iff width).mpr (transfer_local_extension shape extend)
  have nonempty : f ≠ [] := by
    intro nil
    subst f
    exact unsat ⟨fun _ => false,rfl⟩
  have noDirect := binary_declines_wide shape nonempty
  have noBank : denials [] = [] := rfl
  cases cert : (prepare f).any (fun e => reply e [] == some true) with
  | false =>
      simp [fast,guard,noFacts,answer,noBank,noDirect,cert]
  | true =>
      have contrary : fast f = some true := by
        simp [fast,guard,noFacts,answer,noBank,noDirect,cert]
      exact (unsat ((fast_exact f true contrary).mp rfl).2).elim

theorem k33_empty_close : close (prepare ProjectionWidth.K33Parity.cnf) = [] := by
  refine (close_empty_iff (fun r hr => (width_three_distinct r hr).1.le)).mpr ?_
  exact transfer_local_extension width_three_distinct k33_local_extension

theorem k33_fast_declines : fast ProjectionWidth.K33Parity.cnf = none :=
  fast_stalls_of_local_extension width_three_distinct k33_local_extension ProjectionWidth.K33Parity.unsatisfiable

theorem fast_stalls_of_uncovered {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (nonempty : f ≠ []) (all : ∀ p ∈ keys f, LocalModel f [] p)
    (away : ∀ p ∈ keys f, ∃ r ∈ f, ¬ ∃ l ∈ r, l.1 = p.1.1 ∨ l.1 = p.2.1) :
    fast f = none := by
  have width : ∀ r ∈ f,r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have guard := (widthCheck_exact f).mpr width
  have noFacts := (close_empty_iff width).mpr all
  have noDirect := binary_declines_wide shape nonempty
  have ready : (prepare f).any (fun e => reply e [] == some true) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro found
    obtain ⟨e,used,hit⟩ := List.any_eq_true.mp found
    obtain ⟨p,fromKeys,rfl⟩ := List.mem_map.mp used
    obtain ⟨r,seen,untouched⟩ := away p fromKeys
    have never := seed_not_ready seen (shape r seen).1 (key_compatible fromKeys) untouched
    simp [reply,never] at hit
  have noBank : denials [] = [] := rfl
  simp [fast,guard,noFacts,answer,noBank,noDirect,ready]

def affine (f : CNF Nat) : Option Bool :=
  if widthCheck f then probe f else some false

theorem affine_exact : Correct affine := by
  intro f b hit
  by_cases valid : widthCheck f = true
  · have ran : probe f = some b := by simpa [affine,valid] using hit
    exact (probe_sound ran).trans (and_iff_right ((widthCheck_exact f).mp valid)).symm
  · have eq : false = b := by simpa [affine,valid] using hit
    exact iff_of_false (eq ▸ Bool.false_ne_true) (fun member => valid ((widthCheck_exact f).mpr member.1))

theorem affine_poly : ComputableInPolyTime affine encCNF (encOption encBool) :=
  widthCheck_poly.ite probe_poly (const (some false))

def fastWithAffine (f : CNF Nat) : Option Bool :=
  (Feedback.fast f).orElse (fun _ => affine f)

theorem fastWithAffine_exact : Correct fastWithAffine := by
  intro f b hit
  cases prior : Feedback.fast f with
  | none => exact affine_exact f b (by simpa [fastWithAffine,prior] using hit)
  | some c => exact Feedback.fast_exact f b (prior.trans (by simpa [fastWithAffine,prior] using hit))

theorem fastWithAffine_poly : ComputableInPolyTime fastWithAffine encCNF (encOption encBool) := by
  let both := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Feedback.fast_poly affine_poly ((optionSome encBool).comp (snd encCNF encBool))
  exact both.of_enc_eq (fun f => by cases h : Feedback.fast f <;> simp [fastWithAffine,h])

theorem k33_fastWithAffine_rejects : fastWithAffine ProjectionWidth.K33Parity.cnf = some false := by
  have valid := (widthCheck_exact _).mpr (fun r hr => (width_three_distinct r hr).1.le)
  simp [fastWithAffine,k33_fast_declines,affine,valid,k33_global_probe]

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback
