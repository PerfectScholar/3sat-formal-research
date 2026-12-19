import ResidualAffineClauseLearning
import ResidualAffineWidthTwoNative

namespace CanonicalResidual.PhaseJoin.AffineClauseLearning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encNames encEqn encSystem)

abbrev encQuery := encPair encSystem encCNF
abbrev encContext := encPair encQuery encSystem
private abbrev encState := encPair encBool encSystem
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

theorem pin_poly : ComputableInPolyTime pin encLit encEqn := by
  unfold pin
  fun_prop

private theorem right_poly : ComputableInPolyTime
    (fun p : (Equations × Clause Nat) × Literal Nat => p.1.2.any fun r => XORSAT.solve (pin p.2 :: pin r :: p.1.1))
      (encPair (encPair encSystem encRow) encLit) encBool := by
  let arg := encPair (encPair encSystem encRow) encLit
  let ctx := fst arg encLit
  have p := pin_poly.comp ctx.snd'
  have q := pin_poly.comp (snd arg encLit)
  have test := XORSAT.computableInPolyTime_solve.comp (cons' p (cons' q ctx.fst'.fst'))
  exact anyWithInput (fst (encPair encSystem encRow) encLit).snd' test

theorem compatible_poly : ComputableInPolyTime compatible
    (encPair encSystem (encPair encRow encRow)) encBool := by
  let rows := encPair encRow encRow
  let arg := encPair encSystem rows
  let ctx := fst arg encLit
  exact anyWithInput (snd encSystem rows).fst'
    (right_poly.comp ((ctx.fst'.prod ctx.snd'.snd').prod (snd arg encLit)))

attribute [local irreducible] compatible XORSAT.solve AffineWidthTwo.implies

private theorem pairConflict_poly : ComputableInPolyTime
    (fun p : Query => p.2.any fun c => p.2.any fun d => !compatible (p.1,(c,d))) encQuery encBool := by
  let arg := encPair encQuery encRow
  let ctx := fst arg encRow
  have joint := compatible_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod (snd arg encRow)))
  have inner := anyWithInput (test := fun (p : Query × Clause Nat) d => !compatible (p.1.1,(p.2,d)))
    (fst encQuery encRow).snd' (bool_not.comp joint)
  exact anyWithInput (snd encSystem encCNF) inner

theorem derives_poly : ComputableInPolyTime derives (encPair encQuery encEqn) encBool := by
  let q := fst encQuery encEqn
  let e := snd encQuery encEqn
  have direct := AffineWidthTwo.implies_poly.comp (q.fst'.prod e)
  have base := cons' (AffineWidthTwo.negate_poly.comp e) q.fst'
  exact (bool_or' direct (pairConflict_poly.comp (base.prod q.snd'))).of_enc_eq (fun _ => rfl)

private theorem pool_poly : ComputableInPolyTime pool encQuery encSystem := by
  have raw := listAppend' (AffineRows.labels_poly.comp (fst encSystem encCNF))
    ((CNF.computableInPolyTime_distinctVars encNat).comp (snd encSystem encCNF))
  have s := AffineWidthTwo.supports_poly.comp ((AutarkyProfile.dedup_poly encNat).comp raw)
  exact flatMapWithInput s (AffineWidthTwo.alternatives_poly.comp (snd encQuery encNames))

private theorem active_poly : ComputableInPolyTime (fun p : Context × Equations => active p.1 p.2)
    (encPair encContext encSystem) encSystem := by
  let p := fst encContext encSystem
  let arg := encPair encContext encSystem
  let ctx := fst arg encEqn
  have test := bool_not.comp (contains ctx.snd' (snd arg encEqn))
  exact listAppend' p.fst'.fst' (filterWithInput p.snd' test)

private theorem advance_poly : ComputableInPolyTime (fun p : Context × Equations => advance p.1 p.2)
    (encPair encContext encSystem) encSystem := by
  let arg := encPair encContext encSystem
  let ctx := fst arg encEqn
  let e := snd arg encEqn
  have check := derives_poly.comp (((active_poly.comp ctx).prod ctx.fst'.fst'.snd').prod e)
  exact filterWithInput (snd encContext encSystem) (bool_not.comp check)

attribute [local irreducible] advance

private theorem fastStep_poly : ComputableInPolyTime (fun p : Context × State => fastStep p.1 p.2)
    (encPair encContext encState) encState := by
  let original := snd encContext encState
  have next := advance_poly.comp ((fst encContext encState).prod original.snd')
  let len := length_list encEqn
  have same := decide_eq' (len.comp next) (len.comp original.snd')
  have machine := original.fst'.ite original (same.prod next)
  exact machine.of_enc_eq (fun ⟨ctx,s⟩ => by
    simp only [fastStep,Function.comp_apply]
    cases s.1 <;> simp
    exact Bool.eq_iff_iff.mpr (by simp))

private theorem close_poly : ComputableInPolyTime close encContext encSystem := by
  let initial := snd encQuery encSystem
  have cap := initial.polyBounded_length.add (PolyBounded.const 3)
  have computation := iterateWith (par := id) (step := fastStep) id'
    ((length_list encEqn).comp initial) ((const false).prod initial) fastStep_poly cap
    (fun ctx i _ => by
      have h := length_encList_sublist encEqn (run_sublist ctx i)
      change (encSystem (run ctx i).2).length ≤ (encSystem ctx.2).length at h
      simp only [length_encPair,encBool_apply,List.length_cons,List.length_nil]
      change 2 * 1 + 1 + (encSystem (run ctx i).2).length ≤ (encSystem ctx.2).length + 3
      omega)
  exact (snd encBool encSystem).comp computation

theorem enrich_poly : ComputableInPolyTime enrich encQuery encSystem := by
  have ctx := (id' (encIn := encQuery)).prod pool_poly
  exact active_poly.comp (ctx.prod (close_poly.comp ctx))

end CanonicalResidual.PhaseJoin.AffineClauseLearning

#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.derives_poly
#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.enrich_poly
