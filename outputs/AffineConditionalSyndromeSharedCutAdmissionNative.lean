import AffineConditionalSyndromeSharedCutAdmission
import AffineConditionalSyndromeSharedCutNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 950000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev W := encBits
private abbrev U := encUnary
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev K := encPair W (encPair BS BS)
private abbrev H := encPair W S
private abbrev J := encPair K H
private abbrev O := encOption B

theorem overlap_poly : ComputableInPolyTime overlap K U := by
  let rows := snd W (encPair BS BS)
  let left := (flatten W).comp rows.fst'
  let right := (flatten W).comp rows.snd'
  let both := (flatten W).comp (listAppend' rows.fst' rows.snd')
  exact unary_sub' (unary_add' (rank_poly.comp left) (rank_poly.comp right)) (rank_poly.comp both)

attribute [local irreducible] answer propose overlap normalize in
theorem attemptRankFirst_poly (k : Nat) : ComputableInPolyTime (attemptRankFirst k) K O := by
  let target := (fst K H).fst'
  let width := length_bits.comp target
  let hint := (snd K H).snd'
  let samples := (enumerate_poly k).comp (width.prod hint)
  have choices := mapWithInput (f := fun (p : Cut × Interface) h => answer p.1 p.2 h) samples answer_poly
  let run := anyReply_poly.comp (choices.comp (id'.prod propose_poly))
  let fits := unary_le' overlap_poly (const k)
  let rows := snd W (encPair BS BS)
  let supported := inSpan_poly.comp (((flatten W).comp (listAppend' rows.fst' rows.snd')).prod (fst W (encPair BS BS)))
  let execute := (supported.ite (fits.ite run (const none)) (const (some false))).comp normalize_poly
  exact execute.of_enc_eq (fun _ => by simp only [attemptRankFirst,Function.comp_apply,decide_eq_true_eq])

def firstCutRankFirst (k : Nat) (q : Instance) : Option Nat :=
  (positions q).find? (fun i => (attemptRankFirst k (cutAt q i)).isSome)

def scanRankFirst (k : Nat) (q : Instance) : Option Bool :=
  (firstCutRankFirst k q).bind (fun i => attemptRankFirst k (cutAt q i))

theorem scanRankFirst_eq (k : Nat) (q : Instance) : scanRankFirst k q = scan k q := by
  simp only [scanRankFirst,firstCutRankFirst,scan,firstCut,attemptRankFirst_eq]

attribute [local irreducible] attemptRankFirst cutAt in
private theorem firstCutRankFirst_poly (k : Nat) : ComputableInPolyTime (firstCutRankFirst k) I (encOption U) :=
  findWithInput (test := fun q i => (attemptRankFirst k (cutAt q i)).isSome) positions_poly
    (optionIsSome ((attemptRankFirst_poly k).comp cutAt_poly))

attribute [local irreducible] firstCutRankFirst attemptRankFirst cutAt in
theorem scanRankFirst_poly (k : Nat) : ComputableInPolyTime (scanRankFirst k) I O := by
  let run := optionElimWithInput (body := fun q i => attemptRankFirst k (cutAt q i))
    (firstCutRankFirst_poly k) (const none) ((attemptRankFirst_poly k).comp cutAt_poly)
  exact run.of_enc_eq (fun q => by unfold scanRankFirst; cases firstCutRankFirst k q <;> rfl)

def solveRankFirst (q : Instance) : Option Bool :=
  (scanRankFirst 1 q).orElse (fun _ => BasisComponents.solve q)

theorem solveRankFirst_eq (q : Instance) : solveRankFirst q = solve q := by
  simp only [solveRankFirst,solve,scanRankFirst_eq]

attribute [local irreducible] scanRankFirst in
theorem solveRankFirst_poly : ComputableInPolyTime solveRankFirst I O := by
  let run := optionElimWithInput (body := fun (_ : Instance) (v : Bool) => some v)
    (scanRankFirst_poly 1) BasisComponents.solve_poly ((optionSome B).comp (snd I B))
  exact run.of_enc_eq (fun q => by unfold solveRankFirst; cases scanRankFirst 1 q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.RankFirstSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := SharedCut.solveRankFirst (Closure.closed ms)

theorem attempt_eq (ms : Menus) : attempt ms = SharedSplit.attempt ms :=
  SharedCut.solveRankFirst_eq (Closure.closed ms)

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  SharedCut.solveRankFirst_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_eq (f : CNF Nat) : attemptCNF f = SharedSplit.attemptCNF f :=
  attempt_eq (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT :=
  SharedSplit.attemptCNF_sound ((attemptCNF_eq f) ▸ out)

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF encCNF O := by
  unfold attemptCNF
  exact attempt_poly.comp menusFor_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, attemptCNF f = some b)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (attemptCNF f).getD false)
    (optionGetDWithInput attemptCNF_poly (const false)) _ encoding
  intro f
  obtain ⟨v,hv⟩ := total f
  simpa only [hv,Option.getD_some] using attemptCNF_sound hv

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.RankFirstSplit

