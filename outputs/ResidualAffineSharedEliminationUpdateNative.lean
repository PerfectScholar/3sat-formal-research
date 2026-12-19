import ResidualAffineSharedEliminationUpdate
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.AffineSharedElimination.Update

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 1300000
attribute [local irreducible] ComputableInPolyTime AffineSharedElimination.replay AffineSharedElimination.scan

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := encList N
private abbrev E := encAffineEquation N
private abbrev R := XORSAT.Dense.encRow
private abbrev G := XORSAT.encoding
private abbrev S := XORSAT.Dense.encSystem
private abbrev TapeCode := encPair (encList (encOption R)) B
abbrev encBook := encPair L TapeCode
abbrev encStage := encPair encBook TapeCode

theorem prepare_poly : ComputableInPolyTime prepare G encBook :=
  PhaseJoin.AffineRows.labels_poly.prod SignedAffineStamps.certificate_poly

private theorem encode_poly :
    ComputableInPolyTime (fun q : List Nat × AffineEquation Nat => encode q.1 q.2)
      (encPair L E) R := by
  let Q := encPair L E
  let outer := fst Q N
  let var := snd Q N
  have coefficient : ComputableInPolyTime (fun p : List Nat × Nat => XORSAT.coefficient p.1 p.2)
      (encPair L N) B := by
    let p := fst (encPair L N) N
    let label := snd (encPair L N) N
    have mask := mapToBitsWithInput
      (f := fun (p : List Nat × Nat) v => decide (v = p.2))
      (fst L N) (decide_eq' label p.snd')
    exact XORSAT.computableInPolyTime_sum.comp mask
  have fields : ComputableInPolyTime (fun e : AffineEquation Nat => (e.vars,e.rhs)) E (encPair L B) := by
    fun_prop
  let data := fields.comp (snd L E)
  let row := mapToBitsWithInput
    (f := fun (p : List Nat × AffineEquation Nat) v => XORSAT.coefficient p.2.vars v)
    (fst L E) (coefficient.comp (((data.comp outer).fst').prod var))
  exact XORSAT.Dense.encRow_mk_polyTime row data.snd'

theorem project_poly :
    ComputableInPolyTime (fun p : Book × XORSAT.System => project p.1 p.2) (encPair encBook G) S := by
  let env := fst (encPair encBook G) E
  let e := snd (encPair encBook G) E
  let base := env.fst'
  let raw := encode_poly.comp (base.fst'.prod e)
  exact mapWithInput (f := fun (p : Book × XORSAT.System) e =>
    AffineSharedElimination.replay p.1.2.1 (encode p.1.1 e))
    (snd encBook G) (AffineSharedElimination.replay_poly.comp (base.snd'.fst'.prod raw))

theorem install_poly :
    ComputableInPolyTime (fun p : Book × XORSAT.System => install p.1 p.2) (encPair encBook G) encStage := by
  let base := fst encBook G
  let len := (length_list N).comp base.fst'
  exact base.prod (AffineSharedElimination.scan_poly.comp (len.prod project_poly))

theorem accepts_poly :
    ComputableInPolyTime (fun p : Stage × XORSAT.System => accepts p.1 p.2) (encPair encStage G) B := by
  let stage := fst encStage G
  let base := stage.fst'
  let input := encPair encStage G
  let raw := project_poly.comp (base.prod (snd encStage G))
  let env := fst input R
  let e := snd input R
  let replayed := mapWithInput
    (f := fun (p : Stage × XORSAT.System) r => AffineSharedElimination.replay p.1.2.1 r)
    raw (AffineSharedElimination.replay_poly.comp (env.fst'.snd'.fst'.prod e))
  let len := (length_list N).comp base.fst'
  have makeInput : ComputableInPolyTime (fun p : Nat × XORSAT.Dense.System => (⟨p.1,p.2⟩ : XORSAT.Dense.Input))
      (encPair encUnary S) XORSAT.Dense.encInput := by fun_prop
  let check := XORSAT.Dense.computableInPolyTime_decide.comp (makeInput.comp (len.prod replayed))
  exact bool_and' (bool_and' base.snd'.snd' stage.snd'.snd') check

end CanonicalResidual.AffineSharedElimination.Update
