import ResidualTernaryAffineFanoTwoOmissionCheck
import ResidualTernaryAffineFanoPrivateStarNative

/-! Native bit time for admission, the two guards, and testing the templates. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE (fano)
open PhaseJoin.AffineRows (encEqn)

private abbrev N := encNat
private abbrev B := encBool
private abbrev NS := encList N
private abbrev P := BatchBinary.encLit
private abbrev E := encEqn
private abbrev F := encCNF
private abbrev C := BatchBinary.encRow

abbrev Request := Literal Nat × Literal Nat × Form × Eqn
abbrev encRequest := encPair P (encPair P (encPair F E))

private theorem paint_poly (s : Entry) : ComputableInPolyTime (paint s) N B := by
  let on := contains (const (encOut := NS) s.1) (id' (encIn := N))
  apply (on.ite (const (encOut := B) s.2) (const (!s.2))).of_enc_eq
  intro v
  apply congrArg encBool
  simp [paint]

private theorem star_poly (s : Entry) :
    ComputableInPolyTime (star s) E B := by
  let e := fst E N
  let index := snd E N
  let base := equationCheck_poly (read := fun (_ : Eqn) v => paint s v) (id' (encIn := E))
    ((paint_poly s).comp index)
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  let inScope := contains (const (encOut := NS) activeNames) index
  let arg := fst (encPair E N) N
  let v := snd (encPair E N) N
  let read := (paint_poly s).comp v
  let on := decide_eq' v arg.snd'
  have changeRead : ComputableInPolyTime
      (fun q : (Eqn × Nat) × Nat => flipAt (paint s) q.1.2 q.2)
      (encPair (encPair E N) N) B := by
    apply (on.ite (bool_not.comp read) read).of_enc_eq
    intro q
    apply congrArg encBool
    change flipAt (paint s) q.1.2 q.2 = (if decide (q.2 = q.1.2) = true then !(paint s q.2) else paint s q.2)
    simp [flipAt]
  let edge := equationCheck_poly (read := fun (q : Eqn × Nat) v => flipAt (paint s) q.2 v) e changeRead
  let test := allWithInput (test := fun (e : Eqn) v =>
    activeNames.contains v || equationCheck e (flipAt (paint s) v)) vars (bool_or' inScope edge)
  exact bool_and' base test

private theorem fits_poly (s : Entry) : ComputableInPolyTime
    (fun q : Request => fits q.1 q.2.1 q.2.2.1 s) encRequest B := by
  let g := fst P (encPair P (encPair F E))
  let rem := snd P (encPair P (encPair F E))
  let h := rem.fst'
  let todo := rem.snd'.fst'
  let gOK := beq ((paint_poly s).comp g.fst') g.snd'
  let hOK := beq ((paint_poly s).comp h.fst') h.snd'
  have missed : ComputableInPolyTime (fun q : Request =>
      (violations s).all (fun r => !q.2.2.1.contains r)) encRequest B := by
    apply allConst (violations s)
    intro r _
    exact bool_not.comp (contains todo (const (encOut := C) r))
  exact bool_and' gOK (bool_and' hOK missed)

theorem check_poly : ComputableInPolyTime
    (fun q : Request => check q.1 q.2.1 q.2.2.1 q.2.2.2) encRequest B := by
  let rest := snd P (encPair P (encPair F E))
  apply allConst samples
  intro s _
  exact bool_or' (bool_not.comp (fits_poly s)) ((star_poly s).comp rest.snd'.snd')

theorem checked_poly : ComputableInPolyTime
    (fun q : Request => checked q.1 q.2.1 q.2.2.1 q.2.2.2) encRequest (encOption B) := by
  let g := fst P (encPair P (encPair F E))
  let rest := snd P (encPair P (encPair F E))
  let todo := rest.snd'.fst'
  let gOK := contains (const (encOut := NS) activeNames) g.fst'
  let hOK := contains (const (encOut := NS) activeNames) rest.fst'.fst'
  let sub := allWithInput (test := fun (_ : Request) r => fano.contains r) todo
    (contains (const (encOut := F) fano) (snd encRequest C))
  exact (bool_and' gOK (bool_and' hOK sub)).ite ((optionSome B).comp check_poly) (const none)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission
