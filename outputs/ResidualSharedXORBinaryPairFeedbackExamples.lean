import ResidualSharedXORBinaryPairFeedbackNative
import ResidualSharedXORBinaryFeedbackBarrier
import ResidualAffineScopedImage

/-! Pair learning resolves the eight-factor counterexample to single-factor learning. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.Examples

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth
open PrivateXORProjection (Loads)
open ConsequenceClosure (mem_shortWords)
open BinaryCover (Wide)

set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

private abbrev cube := BinaryFeedback.Barrier.cube

private def load (x y z : Bool) : Loads := singletons (0,x) (1,y) (2,z)

private theorem inCube (x y z : Bool) : load x y z ∈ cube.2 :=
  List.mem_flatMap.mpr ⟨x,by cases x <;> simp,List.mem_flatMap.mpr
    ⟨y,by cases y <;> simp,List.mem_map_of_mem (by cases z <;> simp)⟩⟩

private theorem baseWidth : Wide cube.1.2 := fun _ h => (List.not_mem_nil h).elim

private theorem reports (x y : Bool) : [(0,x),(1,y)] ∈ learned cube := by
  apply learned_closed baseWidth
  · apply mem_shortWords.mpr
    refine ⟨le_rfl,?_⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact (BinaryCover.alphabet_scope (inCube x y true)
        (show (load x y true).1 ∈ terms (load x y true) by simp [terms]) _ (by simp [load,singletons])).1
    · exact (BinaryCover.alphabet_scope (inCube x y true)
        (show (load x y true).2.1 ∈ terms (load x y true) by simp [terms]) _ (by simp [load,singletons])).1
  · refine ⟨load x y true,inCube x y true,load x y false,inCube x y false,?_⟩
    intro a _ left right
    cases bit : a 2
    · simpa [load,singletons,PrivateXORProjection.factor,Clause.eval_cons,Literal.eval,bit] using left
    · simpa [load,singletons,PrivateXORProjection.factor,Clause.eval_cons,Literal.eval,bit] using right

theorem cube_pair_refutes : [] ∈ learned cube := by
  have good := learned_valid baseWidth
  rw [good.exactTable]
  apply (summary_mem (frame_width baseWidth good.cap)).mpr
  refine ⟨mem_shortWords.mpr (by simp),?_⟩
  intro a h
  have falseRow := (CNF.eval_eq_true_iff ..).mp (frame_eval.mp h).2 _ (reports (!a 0) (!a 1))
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> simp [Clause.eval_cons,Literal.eval,h₀,h₁] at falseRow

theorem strict_from_single : [] ∉ BinaryFeedback.learned cube := by
  rw [BinaryFeedback.Barrier.cube_quiet]
  intro bad
  exact Bool.false_ne_true (((summary_mem baseWidth).mp bad).2 (fun _ => false) rfl)

theorem cube_entry : solve cube = some false := by
  have width : BinaryCover.wideCheck cube.1.2 = true := (BinaryCover.wideCheck_exact _).mpr baseWidth
  have marker : (learned cube).contains [] = true := List.contains_iff_mem.mpr cube_pair_refutes
  simp only [solve,ite_eq_left width,BinaryFeedback.decideAt,ite_eq_left marker]

private def oneMissing : State :=
  (([],[]),cube.2.filter fun f => !(f == load false false false))

theorem one_missing_sat : Satisfiable oneMissing := by
  refine ⟨fun _ => true,⟨by simp [oneMissing,AffineSystem.Holds],rfl⟩,?_⟩
  intro f used
  obtain ⟨inCube',kept⟩ := List.mem_filter.mp used
  obtain ⟨x,_,rest⟩ := List.mem_flatMap.mp inCube'
  obtain ⟨y,_,rest'⟩ := List.mem_flatMap.mp rest
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp rest'
  cases x <;> cases y <;> cases z <;> first | rfl | cases kept

theorem one_missing_not_refuted : [] ∉ learned oneMissing := by
  intro bad
  obtain ⟨a,model⟩ := one_missing_sat
  have wide : Wide oneMissing.1.2 := fun _ h => (List.not_mem_nil h).elim
  exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp ((learned_valid wide).sound a model) [] bad)

private def gates : List AffineCertificate.Gate :=
  (List.range 8).map fun j => (10+3*j,11+3*j,12+3*j,true)

private def linkRows (g : AffineCertificate.Gate) (f : Loads) : CNF Nat :=
  (f.1.map fun l => [(g.1,false),l]) ++ (f.2.1.map fun l => [(g.2.1,false),l]) ++
    (f.2.2.map fun l => [(g.2.2.1,false),l])

private def links : CNF Nat := (gates.zip cube.2.reverse).flatMap fun p => linkRows p.1 p.2

private def raw : CNF Nat := AffineScopedImage.reify gates links

private theorem raw_becomes_cube :
    normalize (BinaryCover.uniqueRows (AffineScopedShortening.prepare raw).2) = cube := by
  have short : ∀ r ∈ links, r.length ≤ 2 := by decide +kernel
  have clean : ∀ r ∈ links, SignedPropagationSubstitution.tautology r = false := by decide +kernel
  have compiled : (AffineScopedShortening.prepare raw).2 = (AffineScopedImage.repeated gates,links) :=
    Prod.ext (AffineScopedImage.extract_reify gates links short)
      (AffineScopedImage.body_reify gates links short clean)
  rw [compiled]
  rfl

theorem raw_cube_entry : run raw = some false := by
  simpa only [run,solveQuery,raw_becomes_cube] using cube_entry

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.Examples
