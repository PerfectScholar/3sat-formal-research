
import ResidualChainPrivateMixedOrientationSolver
import ResidualChainPrivateMixedOrientationNative
import ResidualChainResourceSolverNative

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (encInstance)
open ChainMatching.Layout (layout_poly)
open ChainMatching.Resources (collisionTable_poly)
open ChainMatching.Resources.Lifting (checked_poly)
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation (decideHorn_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := encInstance N
private abbrev E := encPair N N
private abbrev O := encOption B

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private theorem endpoints_poly : ComputableInPolyTime endpoints R E := by
  let read := listHeadDWithInput (id' (encIn := R)) (const ((0,false) : Literal Nat))
  exact (read.fst'.prod (read.comp (listTail BatchBinary.encLit)).fst').of_enc_eq (fun _ => rfl)

theorem graph_poly : ComputableInPolyTime graph C G :=
  demands_poly.prod ((map endpoints_poly).comp collisionTable_poly)

theorem tryBinary_poly : ComputableInPolyTime tryBinary C O := by
  have width : ComputableInPolyTime (fun f : CNF Nat => f.all (fun r => decide (r.length ≤ 2))) C B :=
    computableInPolyTime_all_length_le 2
  exact width.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem finish_poly : ComputableInPolyTime finish C O := by
  have engine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) tryBinary_poly
    decideHorn_poly ((optionSome B).comp (snd C B))
  exact engine.of_enc_eq (fun f => by cases h : tryBinary f <;> simp [finish,h])

theorem readCNF_poly : ComputableInPolyTime readCNF C (encOption C) := by
  let accepted := (optionSome C).comp id'
  let arranged := (checked_poly.ite accepted (const none)).comp layout_poly
  exact (checked_poly.ite accepted arranged).of_enc_eq (fun _ => rfl)

theorem compressed_poly : ComputableInPolyTime compressed C C :=
  prepared_poly.comp graph_poly

theorem normalized_poly : ComputableInPolyTime normalized C C :=
  compressed_poly.comp (optionGetDWithInput readCNF_poly (const []))

theorem attempt_poly : ComputableInPolyTime attempt C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => finish (compressed g)) readCNF_poly
    (const none) ((finish_poly.comp compressed_poly).comp (snd C C))

theorem solve_poly : ComputableInPolyTime solve C O := by
  have engine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly
    Resource.solve_poly ((optionSome B).comp (snd C B))
  exact engine.of_enc_eq (fun f => by cases h : attempt f <;> simp [solve,h])

#print axioms graph_poly
#print axioms normalized_poly
#print axioms attempt_poly
#print axioms solve_poly

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation
