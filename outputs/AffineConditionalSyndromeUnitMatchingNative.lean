import AffineConditionalSyndromeUnitMatching
import AffineConditionalSyndromeSharedCutAdmissionNative
import ResidualSemanticSupportChoiceMatchingNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching

open Turing.MultiTapeTM ComputableInPolyTime CanonicalResidual.SemanticSupport

set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev W := encBits
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev O := encOption B
private abbrev C := encPair U (encPair N B)
private abbrev CS := encList C

private theorem active_poly : ComputableInPolyTime active W (encList U) := by
  unfold active
  exact filterWithInput (test := fun (w : Bits) j => w.getD j false) (range.comp length_bits)
    (bitsGetDWithInput (fst W U) (snd W U) false)

private theorem singletonSupport_poly : ComputableInPolyTime singletonSupport W B :=
  unary_le' ((length_list U).comp active_poly) (const 1)

attribute [local irreducible] singletonSupport in
theorem check_poly : ComputableInPolyTime check I B := by
  let rows := snd W BS
  let tgt := (fst I S).fst'
  let zeros := (bitsReplicate false).comp (length_bits.comp tgt)
  let hasZero := allWithInput (test := fun (q : Instance) row => row.contains (zeroWord q.1))
    rows (contains (snd I S) zeros)
  let words := (flatten W).comp rows
  let unit := allWithInput (test := fun (_ : Instance) w => singletonSupport w)
    words (singletonSupport_poly.comp (snd I W))
  exact bool_and' hasZero unit

private theorem real_poly : ComputableInPolyTime real U C :=
  (const (encOut := U) 0).prod (unary_to_binary.prod (const (encOut := B) false))

private theorem dummy_poly : ComputableInPolyTime dummy U C :=
  (const (encOut := U) 1).prod (unary_to_binary.prod (const (encOut := B) false))

attribute [local irreducible] real dummy in
private theorem menu_poly :
    ComputableInPolyTime (fun q : Instance × Nat => menu q.1 q.2) (encPair I U) CS := by
  let Q := encPair I U
  let task := fst I U
  let pos := snd I U
  let demanded := bitsGetDWithInput task.fst' pos false
  let input := fst Q U
  let idx := snd Q U
  let rows := input.fst'.snd'
  let choices := listGetDWithInput rows idx ([] : Options)
  let j := input.snd'
  let witness := anyWithInput (test := fun (x : (Instance × Nat) × Nat) w => w.getD x.1.2 false)
    choices (bitsGetDWithInput (snd (encPair Q U) W) (j.comp (fst (encPair Q U) W)) false)
  let candidates := range.comp ((length_list S).comp task.snd')
  let live := filterWithInput
    (test := fun (x : Instance × Nat) i => (x.1.2.getD i []).any (fun w => w.getD x.2 false))
    candidates witness
  exact demanded.ite ((map real_poly).comp live) (cons' (dummy_poly.comp pos) (const []))

attribute [local irreducible] menu in
theorem menus_poly : ComputableInPolyTime menus I (encList CS) :=
  mapWithInput (f := fun q j => menu q j)
    (range.comp (length_bits.comp (fst W BS))) menu_poly

attribute [local irreducible] check menus in
theorem attempt_poly : ComputableInPolyTime attempt I O :=
  check_poly.ite ((optionSome B).comp (ChoiceMatching.decideMatch_poly.comp menus_poly)) (const none)

attribute [local irreducible] attempt BasisComponents.normalize BasisComponents.basis BasisComponents.transform in
theorem attemptInBasis_poly : ComputableInPolyTime attemptInBasis I O := by
  let norm := BasisComponents.normalize_poly
  let bs := BasisComponents.basis_poly.comp norm
  let enough := inSpan_poly.comp (bs.prod norm.fst')
  let ready := BasisComponents.transform_poly.comp (norm.prod bs)
  exact enough.ite (attempt_poly.comp ready) (const (some false))

def solve (q : Instance) : Option Bool :=
  (attemptInBasis q).orElse (fun _ => SharedCut.solveRankFirst q)

theorem solve_retains {q : Instance} {v : Bool} (prior : SharedCut.solveRankFirst q = some v) :
    solve q = some v := by
  cases mode : attemptInBasis q with
  | none => simp [solve,mode,prior]
  | some b =>
    have old := SharedCut.solve_sound ((SharedCut.solveRankFirst_eq q) ▸ prior)
    have eq : b = v := Bool.eq_iff_iff.mpr ((attemptInBasis_sound mode).trans old.symm)
    simp [solve,mode,eq]

theorem solve_sound {q : Instance} {v : Bool} (hit : solve q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases mode : attemptInBasis q with
  | none =>
    have old : SharedCut.solve q = some v := by
      simpa [solve,mode,SharedCut.solveRankFirst_eq] using hit
    exact SharedCut.solve_sound old
  | some b =>
    have eq : b = v := by simpa [solve,mode] using hit
    exact eq ▸ attemptInBasis_sound mode

attribute [local irreducible] attemptInBasis in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let extend := optionElimWithInput (body := fun (_ : Instance) b => some b)
    attemptInBasis_poly SharedCut.solveRankFirst_poly ((optionSome B).comp (snd I B))
  exact extend.of_enc_eq (fun q => by unfold solve; cases attemptInBasis q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.UnitMatching

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.UnitSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := UnitMatching.solve (Closure.closed ms)

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  UnitMatching.solve_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  change UnitMatching.solve (Closure.closed (menusFor f)) = some v at out
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact ((UnitMatching.solve_sound out).trans (Closure.closed_exact nd)).trans
    (((exists_congr fun bits => (learn_none nd bits).symm)).trans (learnThreeSAT_exact f))

theorem attemptCNF_retains {f : CNF Nat} {v : Bool} (out : RankFirstSplit.attemptCNF f = some v) :
    attemptCNF f = some v := by
  change SharedCut.solveRankFirst (Closure.closed (menusFor f)) = some v at out
  change UnitMatching.solve (Closure.closed (menusFor f)) = some v
  exact UnitMatching.solve_retains out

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

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.UnitSplit
