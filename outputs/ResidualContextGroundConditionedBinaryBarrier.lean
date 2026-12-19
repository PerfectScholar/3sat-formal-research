import ResidualContextGroundConditionedBinary
import ResidualAffineFrameFeedbackExamples
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage

/-! A live mixed board whose denied ternary row cannot be refuted by the complete binary summary. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Barrier

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (Satisfiable literal_false)

set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
attribute [local irreducible] setup core query refuted

private def left : List Nat := [0,1,2]
private def right : List Nat := [3,4,5]

def frame : CNF Nat := left.flatMap fun x => right.map fun y => [(x,false),(y,false)]
def gates : List AffineCertificate.Gate := [(0,1,2,true),(3,4,9,false),(5,6,9,false)]
def board : XORSAT.System := gates.map AffineCertificate.equation
def target : Clause Nat := [(6,false),(7,true),(8,true)]
def source : Mixed := (board,frame ++ [target])
def raw : CNF Nat := AffineScopedImage.reify gates (frame ++ [target])

theorem raw_width : ∀ r ∈ raw,r.length ≤ 3 := by
  have all : raw.all (fun r => Decidable.decide (r.length ≤ 3)) = true := by decide +kernel
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp all r used)

theorem raw_decode : Raw.decode raw = source := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem frame_read : Relaxation.binaryFrame source = frame := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem target_in : target ∈ source.2 := List.mem_append_right _ List.mem_cons_self

private theorem found_unused {xs : List Nat} (unique : xs.Nodup) (three : xs.length = 3)
    {q : Clause Nat} (short : q.length ≤ 2) : ∃ x ∈ xs,x ∉ q.map Prod.fst := by
  by_contra no
  have contains : xs ⊆ q.map Prod.fst := fun x inSet =>
    Classical.byContradiction fun missing => no ⟨x,inSet,missing⟩
  have count := unique.length_le_of_subset contains
  rw [three,List.length_map] at count
  omega

private theorem hull_trivial (a : Nat → Bool) : (AffineFrameConsequences.hull frame).Holds a := by
  have thin : ∀ c ∈ frame,c.length ≤ 2 := by
    rw [← frame_read]
    exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  intro e used
  have forced := ((AffineFrameConsequences.hull_iff thin e).mp used).2.2
  exact (AffineFrameFeedback.Examples.both_frames_have_only_trivial_affine_consequences e).1.mp forced a

private theorem complete_pair_keeps_zero {q : Clause Nat} (listed : q ∈ (setup source).2.2)
    (zeroDenies : q.eval (fun _ => false) = false) :
    ∃ a, (core source).Holds a ∧ target.eval a = false ∧ q.eval a = false := by
  rw [setup,frame_read] at listed
  obtain ⟨short,support⟩ := (BinaryCoreSummary.catalog_spec _ _).mp listed
  obtain ⟨x,lx,awayX⟩ := found_unused (xs := left) (by decide) rfl short
  obtain ⟨y,ry,awayY⟩ := found_unused (xs := right) (by decide) rfl short
  let a (v : Nat) := if v == 9 then y == 3 || y == 4 else v == x || v == y || v == 6
  have equations : board.Holds a ∧ target.eval a = false := by
    simp only [left,right,List.mem_cons,List.not_mem_nil,or_false] at lx ry
    rcases lx with rfl | rfl | rfl <;> rcases ry with rfl | rfl | rfl <;>
      exact ⟨(AffineRows.test_exact _ a).mp (by decide +kernel),by decide +kernel⟩
  have onFrame (v : Nat) (inFrame : v ∈ frame.distinctVars) : v < 6 := by
    have bounds : frame.distinctVars.all (fun v => Decidable.decide (v < 6)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp bounds v inFrame)
  have same : q.eval a = q.eval (fun _ => false) := by
    apply Clause.eval_congr
    intro l hl
    have differentX : l.1 ≠ x := fun eq => awayX (eq ▸ List.mem_map_of_mem (f := Prod.fst) hl)
    have differentY : l.1 ≠ y := fun eq => awayY (eq ▸ List.mem_map_of_mem (f := Prod.fst) hl)
    have small := onFrame _ (support l hl)
    have notSix : l.1 ≠ 6 := by omega
    have notNine : l.1 ≠ 9 := by omega
    simp [a,differentX,differentY,notSix,notNine]
  refine ⟨a,?_,equations.2,same.trans zeroDenies⟩
  rw [core]
  apply (AffineRelativeBasis.holds_append ..).mpr
  constructor
  · rw [ContextGround.ambient]
    change (board ++ AffineFrameConsequences.hull (Relaxation.binaryFrame source)).Holds a
    rw [frame_read]
    exact (AffineRelativeBasis.holds_append ..).mpr ⟨equations.1,hull_trivial a⟩
  · intro e used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    change a v + (a v + 0) = false
    rw [add_zero,BooleanRing.add_self]
    rfl

theorem complete_binary_summary_survives : refuted (setup source) target = false := by
  have zero : (query (setup source) target).eval (fun _ => false) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    rw [query]
    intro c used
    rcases List.mem_append.mp used with fromFrame | learned
    · rw [setup] at fromFrame
      exact (CNF.eval_eq_true_iff ..).mp (show (Relaxation.binaryFrame source).eval (fun _ => false) = true by
        rw [frame_read]
        decide +kernel) c fromFrame
    · apply Bool.eq_true_of_not_eq_false
      intro denied
      have ⟨listed,forced⟩ := (summary_exact source target_in c).mp learned
      obtain ⟨a,ambient,off,offC⟩ := complete_pair_keeps_zero listed denied
      exact Bool.false_ne_true (offC.symm.trans (forced a ambient off))
  have live := (TwoSAT.solve_eq_true_iff _).mpr ⟨query_binary source target,⟨_,zero⟩⟩
  simp only [refuted,live,Bool.not_true]

theorem raw_target_survives : target ∈ (prune (Raw.decode raw)).2 := by
  rw [raw_decode]
  exact List.mem_filter.mpr ⟨target_in,by simp [drop,complete_binary_summary_survives]⟩

theorem target_still_entailed {a : Nat → Bool} (affine : board.Holds a)
    (binary : frame.eval a = true) : target.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  have signal : a 6 = true := by
    have offFirst : Literal.eval a (6,false) = false := by
      change (Literal.eval a (6,false) || _) = false at off
      exact (Bool.or_eq_false_iff.mp off).1
    exact (literal_false ..).mp offFirst
  have lp : (⟨left,true⟩ : AffineEquation Nat).Holds a := affine _ List.mem_cons_self
  have u := affine (⟨[3,4,9],false⟩ : AffineEquation Nat) (List.mem_cons_of_mem _ List.mem_cons_self)
  have v := affine (⟨[5,6,9],false⟩ : AffineEquation Nat)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have rightOdd : (⟨right,true⟩ : AffineEquation Nat).Holds a := by
    change a 3 + (a 4 + (a 9 + 0)) = false at u
    change a 5 + (a 6 + (a 9 + 0)) = false at v
    change a 3 + (a 4 + (a 5 + 0)) = true
    cases a3 : a 3 <;> cases a4 : a 4 <;> cases a5 : a 5 <;> cases a9 : a 9 <;>
      simp_all [Bool.add_eq_xor]
  have no := AffineFrameFeedback.Examples.cross_exclusions_refute
  exact no ⟨a,by
    intro e used
    change e ∈ [⟨left,true⟩,⟨right,true⟩] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact lp
    · exact rightOdd,binary⟩

theorem retained_mixed_base_is_live : Satisfiable (board,frame) := by
  let a (v : Nat) := v == 0
  exact ⟨a,(AffineRows.test_exact _ a).mp (by decide +kernel),by decide +kernel⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Barrier
