import AffineConditionalSyndromeEnvelopeReduction
import AffineConditionalSyndromeMatchingAbsorbNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope

open Turing.MultiTapeTM ComputableInPolyTime CanonicalResidual.SemanticSupport
open MatchingAbsorb (Board rank_poly paint_poly paintBlocks_poly)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev B := encBool
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev O := encOption B
private abbrev F := encPair B B
private abbrev N := encList U
private abbrev P := encPair U BS
private abbrev Q := encPair P N

private theorem report_poly :
    ComputableInPolyTime (fun x : Nat × Options => report x.1 x.2) (encPair U S) F := by
  let T := encPair U S
  have read : ComputableInPolyTime (fun p : (Nat × Options) × Bits => p.2.getD p.1.1 false)
      (encPair T W) B := bitsGetDWithInput (snd T W) (fst' (fst T W)) false
  have missing : ComputableInPolyTime (fun p : (Nat × Options) × Bits => !p.2.getD p.1.1 false)
      (encPair T W) B := bool_not.comp read
  let xs := snd U S
  let off := anyWithInput (test := fun (p : Nat × Options) w => !w.getD p.1 false) xs
    missing
  let on := anyWithInput (test := fun (p : Nat × Options) w => w.getD p.1 false) xs read
  exact off.prod on

private theorem mix_poly :
    ComputableInPolyTime (fun x : Parities × Parities => mix x.1 x.2) (encPair F F) F := by
  let p := fst F F
  let q := snd F F
  let off := bool_or' (bool_and' p.fst' q.fst') (bool_and' p.snd' q.snd')
  let on := bool_or' (bool_and' p.fst' q.snd') (bool_and' p.snd' q.fst')
  exact off.prod on

attribute [local irreducible] report mix in
theorem parityAt_poly :
    ComputableInPolyTime (fun p : Instance × Nat => parityAt p.1 p.2) (encPair I U) F := by
  let param := snd I U
  let r := MixedMatching.exceptional_poly.comp (fst I U)
  let bit := bitsGetDWithInput (fst I U).fst' param false
  have starting : ComputableInPolyTime (fun p : Instance × Nat => initial (p.1.1.getD p.2 false))
      (encPair I U) F := (bool_not.comp bit).prod bit
  let saved := fst (encPair U F) S
  let write := report_poly.comp (saved.fst'.prod (snd (encPair U F) S))
  let next := mix_poly.comp (saved.snd'.prod write)
  exact foldlWith (step := fun i st row => mix st (report i row)) param r starting next
    (PolyBounded.const 4) (by intro q i hi; simp [F,encBool_apply])

attribute [local irreducible] parityAt in
theorem lower_poly : ComputableInPolyTime lower I W :=
  mapToBitsWithInput (f := fun q i => !(parityAt q i).1)
    (range.comp (length_bits.comp (fst W BS))) (bool_not.comp parityAt_poly.fst')

attribute [local irreducible] parityAt in
theorem upper_poly : ComputableInPolyTime upper I W :=
  mapToBitsWithInput (f := fun q i => (parityAt q i).2)
    (range.comp (length_bits.comp (fst W BS))) parityAt_poly.snd'

attribute [local irreducible] upper in
theorem omitted_poly : ComputableInPolyTime omitted I N := by
  let X := encPair U W
  let p := fst X U
  let bit := bitsGetDWithInput p.snd' (snd X U) false
  let check := filterWithInput (test := fun (x : Nat × Bits) j => !x.2.getD j false)
    (range.comp (fst U W)) (bool_not.comp bit)
  exact check.comp ((length_bits.comp (fst W BS)).prod upper_poly)

attribute [local irreducible] MatchingAbsorb.rank in
theorem erasable_poly :
    ComputableInPolyTime (fun p : Board × List Nat => erasable p.1 p.2) Q N := by
  let X := encPair Q U
  let env := fst X U
  let i := snd X U
  let p := env.fst'.fst'
  let skip := env.fst'.snd'
  let more := rank_poly.comp (p.prod (cons' i skip))
  let allowed := bool_not.comp (contains skip i)
  let essential := unary_lt' more env.snd'
  let accepted := bool_and' allowed essential
  let candidates := range.comp (fst Q U).fst'.fst'
  let choose := filterWithInput (test := fun (x : (Board × List Nat) × Nat) j =>
    !x.1.2.contains j && decide (MatchingAbsorb.rank x.1.1 (j::x.1.2) < x.2)) candidates accepted
  exact choose.comp (id'.prod rank_poly)

attribute [local irreducible] erasable omitted MatchingAbsorb.paint MatchingAbsorb.paintBlocks
  MixedMatching.ordinary MixedMatching.exceptional in
theorem prepare_poly : ComputableInPolyTime prepare I I := by
  let target := fst W BS
  let m := length_bits.comp target
  let good := MixedMatching.ordinary_poly
  let special := MixedMatching.exceptional_poly
  let mask := erasable_poly.comp ((m.prod good).prod omitted_poly)
  let ctx := m.prod mask
  exact (paint_poly.comp (ctx.prod target)).prod
    (listAppend' (paintBlocks_poly.comp (ctx.prod special)) good)

theorem nonemptyRows_poly : ComputableInPolyTime nonemptyRows BS B := by
  have present : ComputableInPolyTime (fun p : Blocks × Options => !p.2.isEmpty)
      (encPair BS S) B := bool_not.comp ((listIsEmpty' W).comp (snd BS S))
  exact allWithInput (test := fun (_ : Blocks) row => !row.isEmpty) (id' (encIn := BS)) present

attribute [local irreducible] MixedMatching.ordinary in
theorem checkDemand_poly :
    ComputableInPolyTime (fun p : Instance × Bits => checkDemand p.1 p.2) (encPair I W) B := by
  let normal := MixedMatching.ordinary_poly.comp (fst I W)
  exact ChoiceMatching.decideMatch_poly.comp
    (UnitMatching.menus_poly.comp ((snd I W).prod normal))

attribute [local irreducible] checkDemand nonemptyRows lower upper in
theorem shortcut_poly : ComputableInPolyTime shortcut I O := by
  let choices := nonemptyRows_poly.comp MixedMatching.exceptional_poly
  let low := checkDemand_poly.comp (id'.prod lower_poly)
  let high := checkDemand_poly.comp (id'.prod upper_poly)
  let reject := bool_or' (bool_not.comp choices) (bool_not.comp low)
  exact reject.ite (const (some false)) (high.ite (const (some true)) (const none))

def attempt (q : Instance) : Option Bool :=
  (shortcut q).orElse (fun _ => MixedMatching.adaptive (prepare q))

theorem attempt_sound {q : Instance} {v : Bool} (hit : attempt q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases early : shortcut q with
  | some b =>
    have same : b = v := by simpa [attempt,early] using hit
    exact same ▸ shortcut_sound early
  | none =>
    have more : MixedMatching.adaptive (prepare q) = some v := by simpa [attempt,early] using hit
    unfold MixedMatching.adaptive at more
    exact (MixedMatching.attempt_sound more).trans (prepare_exact q)

attribute [local irreducible] shortcut MixedMatching.adaptive prepare in
theorem attempt_poly : ComputableInPolyTime attempt I O := by
  let dispatch := optionElimWithInput (body := fun (_ : Instance) b => some b)
    shortcut_poly (MixedMatching.adaptive_poly.comp prepare_poly) ((optionSome B).comp (snd I B))
  exact dispatch.of_enc_eq (fun q => by unfold attempt; cases shortcut q <;> rfl)

def attemptInBasis (q : Instance) : Option Bool :=
  let r := BasisComponents.normalize q
  let basis := BasisComponents.basis r
  if inSpan basis r.1 then attempt (BasisComponents.transform r basis) else some false

theorem attemptInBasis_sound {q : Instance} {v : Bool} (out : attemptInBasis q = some v) :
    v = true ↔ RePair.HasSum q := by
  let r := BasisComponents.normalize q
  let bs := BasisComponents.basis r
  have wide := BasisComponents.normalize_width q
  change (if inSpan bs r.1 then attempt (BasisComponents.transform r bs) else some false) = some v at out
  cases tested : inSpan bs r.1 with
  | true =>
    exact (attempt_sound (by simpa only [tested,ite_true] using out)).trans
      ((BasisComponents.transform_exact r wide tested).trans (BasisComponents.normalize_exact q).symm)
  | false =>
    have eq : false = v := Option.some.inj (by simpa only [tested,Bool.false_eq_true,ite_false] using out)
    have no := BasisComponents.outside_basis wide tested
    simp [← eq,BasisComponents.normalize_exact q,no]

attribute [local irreducible] attempt BasisComponents.normalize BasisComponents.basis BasisComponents.transform in
theorem attemptInBasis_poly : ComputableInPolyTime attemptInBasis I O := by
  let norm := BasisComponents.normalize_poly
  let bs := BasisComponents.basis_poly.comp norm
  let supports := inSpan_poly.comp (bs.prod norm.fst')
  let coords := BasisComponents.transform_poly.comp (norm.prod bs)
  exact supports.ite (attempt_poly.comp coords) (const (some false))

def solve (q : Instance) : Option Bool :=
  (attemptInBasis q).orElse (fun _ => MatchingAbsorb.solve q)

attribute [local irreducible] attemptInBasis MatchingAbsorb.solve in
theorem solve_sound {q : Instance} {v : Bool} (hit : solve q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases mode : attemptInBasis q with
  | none => exact MatchingAbsorb.solve_sound (by simpa [solve,mode] using hit)
  | some b =>
    have eq : b = v := by simpa [solve,mode] using hit
    exact eq ▸ attemptInBasis_sound mode

attribute [local irreducible] attemptInBasis MatchingAbsorb.solve in
theorem solve_retains {q : Instance} {v : Bool} (prior : MatchingAbsorb.solve q = some v) :
    solve q = some v := by
  cases mode : attemptInBasis q with
  | none => simp [solve,mode,prior]
  | some b =>
    have eq : b = v := Bool.eq_iff_iff.mpr
      ((attemptInBasis_sound mode).trans (MatchingAbsorb.solve_sound prior).symm)
    simp [solve,mode,eq]

attribute [local irreducible] attemptInBasis MatchingAbsorb.solve in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let dispatch := optionElimWithInput (body := fun (_ : Instance) b => some b)
    attemptInBasis_poly MatchingAbsorb.solve_poly ((optionSome B).comp (snd I B))
  exact dispatch.of_enc_eq (fun q => by unfold solve; cases attemptInBasis q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.EnvelopeSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime DemandEnvelope.solve

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := DemandEnvelope.solve (Closure.closed ms)

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  DemandEnvelope.solve_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  change DemandEnvelope.solve (Closure.closed (menusFor f)) = some v at out
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact ((DemandEnvelope.solve_sound out).trans (Closure.closed_exact nd)).trans
    (((exists_congr fun bits => (learn_none nd bits).symm)).trans (learnThreeSAT_exact f))

theorem attemptCNF_retains {f : CNF Nat} {v : Bool} (out : AbsorbedSplit.attemptCNF f = some v) :
    attemptCNF f = some v := by
  change MatchingAbsorb.solve (Closure.closed (menusFor f)) = some v at out
  change DemandEnvelope.solve (Closure.closed (menusFor f)) = some v
  exact DemandEnvelope.solve_retains out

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

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.EnvelopeSplit
