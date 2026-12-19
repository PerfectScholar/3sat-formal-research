import ResidualPhaseChoiceHellyProductSharedAux

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.SharedAux

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open DemandRadius (Job)
open PhaseJoin.AffineRows (encSystem encNames encEqn)

set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev J := encPair encSystem C

private theorem short_poly : ComputableInPolyTime short R B :=
  unary_le' (length_list BatchBinary.encLit) (const (encOut := encUnary) 2)

private theorem body_poly : ComputableInPolyTime body C C :=
  filter short_poly

private theorem check_poly : ComputableInPolyTime check C B :=
  allWithInput (id' (encIn := C)) (bool_or' (short_poly.comp (snd C R)) AffineCertificate.eligible_poly)

private theorem highest_poly : ComputableInPolyTime highest encEqn N := by
  have fields : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars) encEqn encNames := by fun_prop
  have atIndex (i : Nat) : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars.getD i 0) encEqn N := by
    rw [show (fun e : AffineEquation Nat => e.vars.getD i 0) = fun e => e.vars[i]?.getD 0
      from funext fun _ => List.getD_eq_getElem?_getD]
    exact listGetDWithInput fields (const i) 0
  exact binary_max' (binary_max' (atIndex 0) (atIndex 1)) (atIndex 2)

private theorem has_peer_poly : ComputableInPolyTime (fun p : XORSAT.System × AffineEquation Nat => hasPeer p.1 p.2)
    (encPair encSystem encEqn) B := by
  let S := encPair encSystem encEqn
  let e := (fst S encEqn).snd'
  let r := snd S encEqn
  have fields : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars) encEqn encNames := by fun_prop
  have distinct := bool_not.comp (beq r e)
  exact anyWithInput (fst encSystem encEqn) (bool_and' distinct
    (contains (fields.comp r) (highest_poly.comp e)))

private theorem can_hide_poly : ComputableInPolyTime (fun p : Job × AffineEquation Nat => canHide p.1 p.2)
    (encPair J encEqn) B := by
  let job := fst J encEqn
  let eqn := snd J encEqn
  have rhs : ComputableInPolyTime (fun e : AffineEquation Nat => e.rhs) encEqn B := by fun_prop
  have names := (CNF.computableInPolyTime_distinctVars N).comp job.snd'
  exact bool_and' (bool_and' (bool_not.comp (rhs.comp eqn)) (has_peer_poly.comp (job.fst'.prod eqn)))
    (bool_not.comp (contains names (highest_poly.comp eqn)))

theorem hidden_poly : ComputableInPolyTime hidden J encNames := by
  have keeps : ComputableInPolyTime (fun j : Job => j.1.filter (canHide j)) J encSystem :=
    filterWithInput (fst encSystem C) can_hide_poly
  exact (AutarkyProfile.dedup_poly N).comp ((map highest_poly).comp keeps)

theorem run_poly : ComputableInPolyTime run C (encOption J) := by
  let extract := AffineCertificate.extract_poly.prod body_poly
  let projection := PhaseJoin.AffineRows.project_poly.comp ((fst encSystem C).prod hidden_poly)
  let packed := (projection.prod (snd encSystem C)).comp extract
  exact check_poly.ite ((optionSome J).comp packed) (const none)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.SharedAux

