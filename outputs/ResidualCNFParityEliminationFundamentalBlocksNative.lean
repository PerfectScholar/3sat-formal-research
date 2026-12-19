import ResidualCNFParityEliminationFundamentalBlocksWiring
import ResidualFanoRectangleBinaryWiringControls
import ResidualCNFParityEliminationSupportSeparatorsLower

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring

set_option maxHeartbeats 3150000
set_option maxRecDepth 9200
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev C := encCNF
private abbrev S := encParityCNF
private abbrev Q := encParityRow
private abbrev L := encParityLiteral
private abbrev Names := encList N

private theorem shift_poly : ComputableInPolyTime (·+2 : Nat → Nat) N N :=
  binary_add' id' (const 2)

private theorem move_poly : ComputableInPolyTime move L L :=
  ((map shift_poly).comp (fst Names encBool)).prod (snd Names encBool)

theorem source_poly : ComputableInPolyTime source C S := by
  have selected := PairForest.compile_poly.comp (id'.prod PairForest.deck_poly)
  exact (map (map move_poly)).comp selected

private theorem vertices_poly : ComputableInPolyTime vertices C Names := by
  have occurring := CNF.computableInPolyTime_distinctVars N
  exact cons' (const 2) ((map shift_poly).comp occurring)

private theorem spoke_poly : ComputableInPolyTime spoke N Q := by
  let lit (u : Nat) : ComputableInPolyTime (fun v => ([u,v],true)) N L :=
    (cons' (const u) (cons' id' (const ([] : List Nat)))).prod (const true)
  exact cons' (lit 0) (cons' (lit 1) (const []))

theorem pad_poly : ComputableInPolyTime pad C S := by
  have extension := cons' (const (encOut := Q) anchor) ((map spoke_poly).comp vertices_poly)
  exact listAppend' source_poly extension

def image (f : CNF Nat) : ParityCNF :=
  if EUThreeSAT.syntaxCheck f then pad f else pad rejectionSource

def Problem : Set ParityCNF := {f | Shape f ∧ OneBlock f ∧ ∃ a, parityEval f a = true}

private theorem rejection_shape : rejectionSource.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem rejection_unsat : ¬ ∃ a, rejectionSource.evalNAE a = true :=
  fun sat => rejection_encoded_false
    ((CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.encode_exact rejection_shape).mpr sat)

theorem image_block (f : CNF Nat) : Shape (image f) ∧ OneBlock (image f) := by
  unfold image
  split
  · rename_i checked
    have proper := (EUThreeSAT.syntaxCheck_iff f).mp checked
    exact ⟨pad_shape proper,pad_barrier proper⟩
  · exact ⟨pad_shape rejection_shape,pad_barrier rejection_shape⟩

theorem image_exact (f : CNF Nat) :
    (∃ a, parityEval (image f) a = true) ↔ f ∈ NAEEUThreeSAT := by
  unfold image
  split
  · rename_i checked
    have proper := (EUThreeSAT.syntaxCheck_iff f).mp checked
    rw [pad_sat proper]
    exact ⟨fun sat => ⟨proper,sat⟩,And.right⟩
  · rename_i malformed
    rw [pad_sat rejection_shape]
    exact iff_of_false rejection_unsat (fun h => malformed ((EUThreeSAT.syntaxCheck_iff f).mpr h.1))

theorem image_poly : ComputableInPolyTime image C S :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite pad_poly (const (pad rejectionSource))

theorem reduction : PolyTimeReducible C S NAEEUThreeSAT Problem :=
  ⟨image,image_poly,fun f => by
    have ⟨shape,block⟩ := image_block f
    exact ⟨fun source => ⟨shape,block,(image_exact f).mpr source⟩,fun out => (image_exact f).mp out.2.2⟩⟩

theorem one_block_npHard : NPHard S Problem := NAEEUThreeSAT_npHard.trans reduction

theorem P_eq_NP_if_one_block_solver (solve : ParityCNF → Bool)
    (time : ComputableInPolyTime solve S encBool)
    (correct : ∀ f, Shape f → OneBlock f → (solve f = true ↔ ∃ a, parityEval f a = true))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P (mem_P.mpr
    ⟨solve ∘ image,time.comp image_poly,fun f => by
      have ⟨shape,component⟩ := image_block f
      exact ((correct _ shape component).trans (image_exact f)).symm⟩) enc

namespace Controls

private abbrev signedPair :=
  CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.Controls.signedPair

theorem opposite_wirings :
    (∃ a, parityEval (image signedPair) a = true) ∧ (¬ ∃ a, parityEval (image rejectionSource) a = true) := by
  have fit : signedPair ∈ NAEEUThreeSAT :=
    ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),⟨fun _ => false,by decide +kernel⟩⟩
  exact ⟨(image_exact _).mpr fit,fun sat => rejection_unsat ((image_exact _).mp sat).2⟩

theorem same_wiring_support :
    supportEdges (image signedPair) = supportEdges (image rejectionSource) := by
  decide +kernel

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators.Controls
  (book center left right support_book book_solved)

theorem book_one_block (n : Nat) : OneBlock (book n) := by
  classical
  let es := supportEdges (book n)
  have basis := greedyTree_spans (supportEdges_nodup (book n))
  have shared : center ∈ es := (support_book n center).mpr (Or.inl rfl)
  refine ⟨center,shared,?_⟩
  intro e used
  apply (sameBlock_of_clip basis).mpr
  intro tag partitions
  rcases (support_book n e).mp used with rfl | ⟨i,hi,rfl | rfl⟩
  · rfl
  · have rightHere : right i ∈ es := (support_book n (right i)).mpr (Or.inr ⟨i,hi,Or.inr rfl⟩)
    exact (triangle_tags partitions (by decide : 1 ≠ 2) (by omega : 1 ≠ i+3) (by omega : 2 ≠ i+3)
      shared used rightHere).1
  · have leftHere : left i ∈ es := (support_book n (left i)).mpr (Or.inr ⟨i,hi,Or.inl rfl⟩)
    exact (triangle_tags partitions (by decide : 1 ≠ 2) (by omega : 1 ≠ i+3) (by omega : 2 ≠ i+3)
      shared leftHere used).2

theorem book_departs_from_partition (n : Nat) :
    OneBlock (book n) ∧ Separators.run 2 (book n) = some true :=
  ⟨book_one_block n,book_solved n⟩

end Controls
end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring
