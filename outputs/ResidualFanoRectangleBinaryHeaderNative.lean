import ResidualFanoRectangleBinaryHeaderTasks
import ResidualFanoRectangleBinaryWiringControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.BinaryHeader

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 2250000
set_option maxRecDepth 8000

def Covered (f : CNF Nat) : Prop :=
  Wired f ∧ LocalBinary.Binary (TwoPort.header f) ∧
    ∀ s ∈ TwoPort.parts f,(TwoPort.task f s).2.length = 3 ∧
      ∀ pins : Clause Nat,(Compose.localSolve (TwoPort.withPins ((TwoPort.task f s).1,pins))).isSome = true

def checkedImage (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then shifted f else shifted rejectionSource

theorem shifted_covered (f : CNF Nat) : Covered (shifted f) :=
  ⟨encodeAt_wired (Or.inr (Or.inl rfl)) f,shifted_header_binary f,fun _ hs => task_decided hs⟩

theorem checkedImage_covered (f : CNF Nat) : Covered (checkedImage f) := by
  unfold checkedImage
  split
  · exact shifted_covered f
  · exact shifted_covered rejectionSource

theorem shifted_sat (f : CNF Nat) : (shifted f).Satisfiable ↔ (encode f).Satisfiable :=
  exists_congr (fun a => encodeAt_eval (Or.inr (Or.inl rfl)) f a)

theorem checkedImage_exact (f : CNF Nat) : (checkedImage f).Satisfiable ↔ f ∈ NAEEUThreeSAT := by
  have same : (checkedImage f).Satisfiable ↔ (image f).Satisfiable := by
    unfold checkedImage image
    split
    · exact shifted_sat f
    · exact shifted_sat rejectionSource
  exact same.trans (image_exact f)

theorem checkedImage_poly : ComputableInPolyTime checkedImage encCNF encCNF :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite (encodeAt_poly 5) (const (shifted rejectionSource))

theorem scoped_reduction :
    PolyTimeReducible encCNF encCNF NAEEUThreeSAT {f | Covered f ∧ f.Satisfiable} :=
  ⟨checkedImage,checkedImage_poly,fun f => ⟨fun yes => ⟨checkedImage_covered f,(checkedImage_exact f).mpr yes⟩,
    fun yes => (checkedImage_exact f).mp yes.2⟩⟩

theorem scoped_npHard : NPHard encCNF {f | Covered f ∧ f.Satisfiable} :=
  NAEEUThreeSAT_npHard.trans scoped_reduction

theorem P_eq_NP_if_scoped_solver (solver : CNF Nat → Bool)
    (runtime : ComputableInPolyTime solver encCNF encBool)
    (correct : ∀ f,Covered f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P (mem_P.mpr
    ⟨solver ∘ checkedImage,runtime.comp checkedImage_poly,
      fun f => ((correct _ (checkedImage_covered f)).trans (checkedImage_exact f)).symm⟩) enc

theorem shifted_declines_at_two_ports {f : CNF Nat} (nonempty : 0 < f.length) :
    TwoPort.run (shifted f) = none := by
  obtain ⟨s,hs,_,_⟩ := each_packet_discovered nonempty
  have width := (task_decided hs).1
  have over : ¬ (TwoPort.task (shifted f) s).2.length ≤ 2 := by rw [width]; decide
  have absent : TwoPort.summary (TwoPort.task (shifted f) s) = none := by simp [TwoPort.summary,over]
  have missing : ¬ ((TwoPort.parts (shifted f)).map (fun block =>
      TwoPort.summary (TwoPort.task (shifted f) block))).all Option.isSome = true := by
    intro complete
    have tested := List.all_eq_true.mp complete _ (List.mem_map_of_mem hs)
    simp [absent] at tested
  simp [TwoPort.run,TwoPort.prepare,TwoPort.assemble,missing]

theorem shifted_opposite_examples :
    (checkedImage BinaryWiring.Controls.signedPair).Satisfiable ∧
      ¬ (checkedImage rejectionSource).Satisfiable ∧
      Covered (checkedImage BinaryWiring.Controls.signedPair) ∧ Covered (checkedImage rejectionSource) := by
  have sat := BinaryWiring.Controls.opposite_wired_images.1
  refine ⟨(checkedImage_exact _).mpr ((image_exact _).mp sat),?_,checkedImage_covered _,checkedImage_covered _⟩
  have checked : EUThreeSAT.syntaxCheck rejectionSource = true := by decide +kernel
  rw [checkedImage,ite_eq_left checked]
  exact fun h => rejection_encoded_false ((shifted_sat _).mp h)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.BinaryHeader
