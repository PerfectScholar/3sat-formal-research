import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullMoveNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullPairControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open TallyBank (ValidState)
open Combined.Controls (fanoState triad)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem fano_all_skipped :
    (CliqueBalance.pairs fanoState.2).length=21 ∧
      (CliqueBalance.pairs fanoState.2).all (fun p=>skip p.1 p.2)=true := by decide +kernel

theorem fano_board_empty : board 3 fanoState=[] := by decide +kernel

theorem fano_pair_board_empty : Pair.pairBoard 3 fanoState=[] := by
  have valid : ValidState 3 fanoState := (TallyBank.Closure.validFlag_exact 3 _).mp (by decide +kernel)
  rw [←board_exact 3 fanoState valid]
  exact fano_board_empty

theorem fano_unchanged : Pair.strengthen 3 fanoState=fanoState := by
  unfold Pair.strengthen
  rw [fano_pair_board_empty,List.append_nil]

theorem fano_local_empty : fanoState.2.all (fun r=>(Shared.summary 3 r).1.isEmpty)=true := by decide +kernel

theorem fano_no_affine_background :
    Shared.background (Pair.strengthen 3 fanoState).1 (Shared.plans 3 (Pair.strengthen 3 fanoState))=[] := by
  rw [fano_unchanged]
  decide +kernel

theorem contrast_not_skipped : skip Pair.Controls.first Pair.Controls.second=false := by decide +kernel

private theorem triad_mixed (x y z : Nat) (a : Nat→Bool) (fit : Direction.Holds a (triad [x,y,z])) :
    CanonicalResidual.NAE.Mixed ([x,y,z].toFinset) a := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z
  · simp [triad,Direction.Holds,Gram.read,Gram.entryValue,Gram.spinVal,hx,hy,hz] at fit
  · exact ⟨z,by simp,x,by simp,hz,hx⟩
  · exact ⟨y,by simp,x,by simp,hy,hx⟩
  · exact ⟨y,by simp,x,by simp,hy,hx⟩
  · exact ⟨x,by simp,y,by simp,hx,hy⟩
  · exact ⟨x,by simp,y,by simp,hx,hy⟩
  · exact ⟨x,by simp,z,by simp,hx,hz⟩
  · simp [triad,Direction.Holds,Gram.read,Gram.entryValue,Gram.spinVal,hx,hy,hz] at fit

theorem fano_unsat : ¬∃ a,Direction.Models fanoState a := by
  rintro ⟨a,fit⟩
  apply CanonicalResidual.NAE.fano_not_colored
  refine ⟨a,?_⟩
  intro e em
  obtain ⟨vs,vm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp em)
  have live := fit.2 (triad vs) (List.mem_map_of_mem vm)
  have len : vs.length=3 := by
    have all : CanonicalResidual.NAE.fanoTriples.all (fun xs=>xs.length==3)=true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp all vs vm)
  cases vs with
  | nil => simp at len
  | cons x xs =>
    cases xs with
    | nil => simp at len
    | cons y ys =>
      cases ys with
      | nil => simp at len
      | cons z zs =>
        have empty : zs=[] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at len
          omega
        subst zs
        exact triad_mixed x y z a live

#print axioms fano_all_skipped
#print axioms fano_pair_board_empty
#print axioms fano_unchanged
#print axioms fano_local_empty
#print axioms fano_no_affine_background
#print axioms contrast_not_skipped
#print axioms fano_unsat

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move.Controls
