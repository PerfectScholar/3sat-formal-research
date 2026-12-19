import ResidualAffinePhaseMaskGramDifference

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)

set_option maxHeartbeats 1800000

private abbrev T := encTable
private abbrev E := encEntry
private abbrev G := encSystem
private abbrev I := encIntBin
private abbrev O := encOption T
private abbrev D := encPair T E
private abbrev A := encPair D T

theorem negateTable_poly : ComputableInPolyTime negateTable T T := by
  have entry := (fst G I).prod (intBin_neg.comp (snd G I))
  exact map entry

attribute [local irreducible] negateTable in
theorem defect_poly : ComputableInPolyTime defect D T :=
  cons' (snd T E) (negateTable_poly.comp (fst T E))

attribute [local irreducible] defect Support.hull energy in
theorem subtract_poly : ComputableInPolyTime subtract D O := by
  let arg := encPair A G
  let ctx := fst A G
  let inner := snd A G
  let point := ctx.fst'.snd'
  have negative := inner.prod (intBin_neg.comp point.snd')
  have last := cons' negative (const ([] : Table))
  have error := listAppend' ctx.snd' last
  have zero := intBin_isZero.comp (energy_poly.comp error)
  have merge := (optionSome T).comp (cons' point last)
  have single := (optionSome T).comp (cons' (snd T E) (const ([] : Table)))
  have branch : ComputableInPolyTime
      (fun p : (Table × Entry) × Table => some [p.1.2]) A O :=
    single.comp (fst D T)
  have body := ite_decide zero merge (const none)
  have chosen := Support.hull_poly.comp (snd D T)
  have test := optionElimWithInput (body := fun (p : (Table × Entry) × Table) inner =>
    if energy (p.2 ++ [(inner,-p.1.2.2)]) = 0 then some (shell p.1.2.1 inner p.1.2.2) else none)
    chosen branch (body.of_enc_eq (fun p => by
      by_cases h : energy (p.1.2 ++ [(p.2,-p.1.1.2.2)]) = 0 <;>
        simp [Function.comp_apply,h,shell]))
  have machine := test.comp (id'.prod defect_poly)
  exact machine.of_enc_eq (fun p => by
    cases h : Support.hull (defect p) with
    | none => simp [subtract,Function.comp_apply,h,Option.elim]
    | some H =>
      by_cases z : energy (defect p ++ [(H,-p.2.2)]) = 0 <;>
        simp [subtract,withInner,Function.comp_apply,h,z,Option.elim])

attribute [local irreducible] Support.hull subtract in
theorem recognize_poly : ComputableInPolyTime recognize (encPair T I) O := by
  let ctx := fst (encPair T I) G
  let H := snd (encPair T I) G
  have body := subtract_poly.comp (ctx.fst'.prod (H.prod ctx.snd'))
  exact optionElimWithInput (body := fun (p : Table × Int) H => subtract (p.1,(H,p.2)))
    (Support.hull_poly.comp (fst T I)) (const (some ([] : Table))) body

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference
