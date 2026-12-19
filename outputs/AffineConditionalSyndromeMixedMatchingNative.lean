import AffineConditionalSyndromeMixedMatching
import AffineConditionalSyndromeUnitMatchingNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MixedMatching

open Turing.MultiTapeTM ComputableInPolyTime CanonicalResidual.SemanticSupport

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev B := encBool
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev R := encOption S
private abbrev O := encOption B
private abbrev P := encPair U W
private abbrev D := encPair BS BS

private theorem regular_poly :
    ComputableInPolyTime (fun p : Bits × Options => regular p.1 p.2) (encPair W S) B := by
  let xs := fst W S
  let row := cons' (snd W S) (const ([] : Blocks))
  apply (UnitMatching.check_poly.comp (xs.prod row)).of_enc_eq
  intro p
  simp [UnitMatching.check,regular,Function.comp_apply]

theorem ordinary_poly : ComputableInPolyTime ordinary I BS :=
  filterWithInput (test := fun (q : Instance) row => regular q.1 row)
    (snd W BS) (regular_poly.comp ((fst I S).fst'.prod (snd I S)))

theorem exceptional_poly : ComputableInPolyTime exceptional I BS :=
  filterWithInput (test := fun (q : Instance) row => !regular q.1 row)
    (snd W BS) (bool_not.comp (regular_poly.comp ((fst I S).fst'.prod (snd I S))))

theorem collect_poly :
    ComputableInPolyTime (fun p : Params × Blocks × Blocks => collect p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair P D) R := by
  let par := fst P D
  let input := snd P D
  let whole := listAppend' input.fst' input.snd'
  let count := (length_list S).comp input.fst'
  exact frontierAfter_poly.comp ((par.prod whole).prod count)

attribute [local irreducible] ordinary in
theorem finish_poly :
    ComputableInPolyTime (fun p : Instance × Options => finish p.1 p.2) (encPair I S) B := by
  let Q := encPair I S
  let prepare := ((fst I S).fst'.prod (ordinary_poly.comp (fst I S))).prod (snd I S)
  let p := fst Q W
  let target := p.fst'.fst'
  let subtotal := snd Q W
  let goal := twoXor_poly.comp ((length_bits.comp target).prod (subtotal.prod target))
  let query := goal.prod p.fst'.snd'
  let each := ChoiceMatching.decideMatch_poly.comp (UnitMatching.menus_poly.comp query)
  let run := anyWithInput
    (test := fun (p : Instance × Options) s => ChoiceMatching.decideMatch
      (UnitMatching.menus (remainder p.1.1 s,p.1.2))) (snd I S) each
  exact run.comp prepare

attribute [local irreducible] collect finish ordinary exceptional in
theorem attempt_poly :
    ComputableInPolyTime (fun p : Nat × Instance => attempt p.1 p.2) (encPair U I) O := by
  let q := snd U I
  let cap := fst U I
  let ready := cap.prod q.fst'
  let slots := (exceptional_poly.comp q).prod (ordinary_poly.comp q)
  let chosen := collect_poly.comp (ready.prod slots)
  let probe := finish_poly.comp (((fst (encPair U I) S).snd').prod (snd (encPair U I) S))
  apply (optionElimWithInput (body := fun (p : Nat × Instance) xs => some (finish p.2 xs))
    chosen (const none) ((optionSome B).comp probe)).of_enc_eq
  intro p
  let f := collect p.1 p.2.1 (exceptional p.2) (ordinary p.2)
  change O (f.map (finish p.2)) = O (f.elim none (fun xs => some (finish p.2 xs)))
  cases f <;> rfl

attribute [local irreducible] attempt UnitMatching.solve

def adaptive (q : Instance) : Option Bool := attempt ((encInstance q).length+1) q

theorem adaptive_poly : ComputableInPolyTime adaptive I O := by
  have grow : ComputableInPolyTime (fun q : Instance => ((encInstance q).length+1,q))
      I (encPair U I) :=
    (unary_add' (encoding_length I) (const 1)).prod (id' (encIn := I))
  unfold adaptive
  exact attempt_poly.comp grow

theorem adaptive_within_log {q : Instance}
    (small : ∀ i ≤ (exceptional q).length,
      cutRank (span q.1.length ((exceptional q).take i).flatten)
        (span q.1.length (((exceptional q).drop i) ++ ordinary q).flatten) ≤
          Nat.log 2 ((encInstance q).length+1)) : ∃ v, adaptive q = some v := by
  apply attempt_within
  intro i hi
  rw [List.nil_append]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (small i hi)).trans
    (Nat.pow_log_le_self 2 (by omega))

theorem adaptive_within_rank {q : Instance}
    (small : Module.finrank Bool (span q.1.length (exceptional q).flatten) ≤
      Nat.log 2 ((encInstance q).length+1)) : ∃ v, adaptive q = some v :=
  attempt_within (budget_of_rank small (Nat.pow_log_le_self 2 (by omega)))

attribute [local irreducible] adaptive

def attemptInBasis (q : Instance) : Option Bool :=
  let norm := BasisComponents.normalize q
  let bs := BasisComponents.basis norm
  if inSpan bs norm.1 then adaptive (BasisComponents.transform norm bs) else some false

theorem attemptInBasis_sound {q : Instance} {v : Bool} (out : attemptInBasis q = some v) :
    v = true ↔ RePair.HasSum q := by
  let n := BasisComponents.normalize q
  let bs := BasisComponents.basis n
  have wide := BasisComponents.normalize_width q
  change (if inSpan bs n.1 then adaptive (BasisComponents.transform n bs) else some false) = some v at out
  cases tested : inSpan bs n.1 with
  | true =>
    have yes : adaptive (BasisComponents.transform n bs) = some v :=
      by simpa only [tested,ite_true] using out
    unfold adaptive at yes
    exact (attempt_sound yes).trans
      ((BasisComponents.transform_exact n wide tested).trans (BasisComponents.normalize_exact q).symm)
  | false =>
    have eq : false = v := Option.some.inj (by simpa only [tested,Bool.false_eq_true,ite_false] using out)
    have no := BasisComponents.outside_basis wide tested
    simp [← eq,BasisComponents.normalize_exact q,no]

attribute [local irreducible] BasisComponents.normalize BasisComponents.basis BasisComponents.transform in
theorem attemptInBasis_poly : ComputableInPolyTime attemptInBasis I O := by
  let norm := BasisComponents.normalize_poly
  let bs := BasisComponents.basis_poly.comp norm
  let supported := inSpan_poly.comp (bs.prod norm.fst')
  let coords := BasisComponents.transform_poly.comp (norm.prod bs)
  exact supported.ite (adaptive_poly.comp coords) (const (some false))

def solve (q : Instance) : Option Bool :=
  (attemptInBasis q).orElse (fun _ => UnitMatching.solve q)

theorem solve_sound {q : Instance} {v : Bool} (hit : solve q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases mode : attemptInBasis q with
  | none => exact UnitMatching.solve_sound (by simpa [solve,mode] using hit)
  | some b =>
    have eq : b = v := by simpa [solve,mode] using hit
    exact eq ▸ attemptInBasis_sound mode

theorem solve_retains {q : Instance} {v : Bool} (prior : UnitMatching.solve q = some v) :
    solve q = some v := by
  cases mode : attemptInBasis q with
  | none => simp [solve,mode,prior]
  | some b =>
    have eq : b = v := Bool.eq_iff_iff.mpr
      ((attemptInBasis_sound mode).trans (UnitMatching.solve_sound prior).symm)
    simp [solve,mode,eq]

attribute [local irreducible] attemptInBasis in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let dispatch := optionElimWithInput (body := fun (_ : Instance) b => some b)
    attemptInBasis_poly UnitMatching.solve_poly ((optionSome B).comp (snd I B))
  exact dispatch.of_enc_eq (fun q => by unfold solve; cases attemptInBasis q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.MixedMatching

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.MixedSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime MixedMatching.solve

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := MixedMatching.solve (Closure.closed ms)

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  MixedMatching.solve_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  change MixedMatching.solve (Closure.closed (menusFor f)) = some v at out
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact ((MixedMatching.solve_sound out).trans (Closure.closed_exact nd)).trans
    (((exists_congr fun bits => (learn_none nd bits).symm)).trans (learnThreeSAT_exact f))

theorem attemptCNF_retains {f : CNF Nat} {v : Bool} (out : UnitSplit.attemptCNF f = some v) :
    attemptCNF f = some v := by
  change UnitMatching.solve (Closure.closed (menusFor f)) = some v at out
  change MixedMatching.solve (Closure.closed (menusFor f)) = some v
  exact MixedMatching.solve_retains out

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

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.MixedSplit
