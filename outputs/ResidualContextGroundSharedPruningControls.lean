import ResidualContextGroundSharedPruning
import ResidualContextGroundSeparatorPairControls
import ResidualAffineScopedShortening

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Control

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope

set_option maxHeartbeats 1800000
set_option maxRecDepth 13500

def firstGate : AffineCertificate.Gate := (0,1,2,false)
def secondGate : AffineCertificate.Gate := (0,1,3,false)
def board : XORSAT.System := [AffineCertificate.equation firstGate,AffineCertificate.equation secondGate]
def target (sign : Bool) : Clause Nat := [(2,sign),(3,true),(4,true)]
def other : Clause Nat := [(2,false),(3,true),(4,false)]
def source (sign : Bool) : Mixed := (board,[target sign,other])
def raw (sign : Bool) : CNF Nat := AffineScopedImage.reify [firstGate,secondGate] [target sign,other]

theorem raw_width (sign : Bool) : ∀ r ∈ raw sign,r.length ≤ 3 := by
  have all : (raw sign).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by cases sign <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)

theorem raw_decoded (sign : Bool) : Raw.decode (raw sign) = source sign := by
  cases sign <;> apply beq_iff_eq.mp <;> decide +kernel

theorem rows_removed_together : (prune (source false)).2 = [] := by
  apply beq_iff_eq.mp
  decide +kernel

theorem flipped_row_retained : (prune (source true)).2 = [target true] := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem zero_board : board.Holds (fun _ => false) := by
  intro e used
  simp only [board,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> decide

private theorem last_board : board.Holds (fun v => v == 4) := by
  intro e used
  simp only [board,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> decide

theorem flipped_row_needed : ∃ a : Nat → Bool, board.Holds a ∧
    other.eval a = true ∧ (target true).eval a = false :=
  ⟨fun _ => false,zero_board,by decide,by decide⟩

attribute [local irreducible] AffineScopedShortening.batch in
theorem full_support_shortening_leaves_target :
    AffineScopedShortening.cut (AffineScopedShortening.batch
      (board,AffineScopedShortening.jobs (source false).2)).2 (target false) = some (target false) := by
  let full := AffineScopedShortening.order3 (2,3,4)
  let jobs := AffineScopedShortening.jobs (source false).2
  have absent (b : Bool) : (full,b) ∉ (AffineScopedShortening.batch (board,jobs)).2 := by
    intro used
    have forced := ((AffineScopedShortening.batch_exact board jobs (full,b)).mp used).2
    have zero : (AffineScopedShortening.equation (full,b)).Holds (fun _ => false) := forced _ zero_board
    have last : (AffineScopedShortening.equation (full,b)).Holds (fun v => v == 4) := forced _ last_board
    change false = b at zero
    change true = b at last
    exact Bool.false_ne_true (zero.trans last.symm)
  have neitherFalse := absent false
  have neitherTrue := absent true
  have nontrivial : SignedPropagationSubstitution.tautology (target false) = false := by decide +kernel
  unfold AffineScopedShortening.cut
  rw [nontrivial,ite_eq_right Bool.false_ne_true]
  change (if (AffineScopedShortening.batch (board,jobs)).2.contains (full,false) then none
    else if (AffineScopedShortening.batch (board,jobs)).2.contains (full,true) then
      some [(2,false),(3,true)] else some (target false)) = _
  simp only [List.contains_iff_mem,neitherFalse,neitherTrue,ite_false]

theorem raw_solved_after_shared_pruning (rank cap held width : Nat) :
    solveCNF rank cap held width (raw false) = some true := by
  have reduced : attempt rank cap held width (Raw.decode (raw false)) = some true := by
    rw [raw_decoded,attempt,decideReduced,rows_removed_together]
    change some (XORSAT.solve board) = some true
    rw [(XORSAT.solve_eq_true_iff board).mpr ⟨fun _ => false,zero_board⟩]
  rw [solveCNF,reduced,Option.orElse_some]

def mixedTarget : Clause Nat := [(0,false),(1,true),(6,true)]
def mixedSource : Mixed :=
  ((Pair.Control.source false).1,Pair.Control.wires ++ [mixedTarget])

theorem mixed_uses_affine_frame_feedback :
    (prune mixedSource).2 = Pair.Control.wires ∧
      binaryRejects (GuardImplicationTable.build (Relaxation.binaryQuery mixedSource)) mixedTarget = false := by
  constructor
  · apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel

theorem mixed_board_alone_cannot_erase : ∃ a : Nat → Bool, mixedSource.1.Holds a ∧ mixedTarget.eval a = false := by
  refine ⟨fun v => v == 0 || v == 2,?_,by decide⟩
  intro e used
  simp only [mixedSource,Pair.Control.source,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> decide

def binarySource : Mixed := ([],[[(2,false),(3,true)],target false])

theorem binary_deletion_beyond_affine_plan :
    (prune binarySource).2 = [[(2,false),(3,true)]] ∧ target false ∉ affinePlan binarySource := by
  constructor
  · apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel

def combinedTarget : Clause Nat := [(1,false),(0,true),(3,true)]
def combinedBase : Mixed := ([AffineCertificate.equation (0,1,2,false)],[[(1,false),(2,false)]])
def combinedSource : Mixed := (combinedBase.1,combinedBase.2 ++ [combinedTarget])

theorem two_relaxations_miss_joint_consequence :
    (prune combinedSource).2 = combinedSource.2 ∧
      ∀ a, Feedback.Units.Model combinedBase a → combinedTarget.eval a = true := by
  constructor
  · apply beq_iff_eq.mp
    decide +kernel
  · intro a model
    have p := model.1 (AffineCertificate.equation (0,1,2,false)) (by simp [combinedBase])
    have q := (CNF.eval_eq_true_iff ..).mp model.2 [(1,false),(2,false)] (by simp [combinedBase])
    have p : a 0 + (a 1 + (a 2 + false)) = false := p
    cases a0 : a 0 <;> cases a1 : a 1 <;> cases a2 : a 2 <;>
      simp_all [combinedTarget,Clause.eval_cons,Literal.eval,Bool.add_eq_xor]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Control
