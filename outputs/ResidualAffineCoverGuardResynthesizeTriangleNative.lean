import ResidualAffineCoverGuardResynthesizeTriangle
import ResidualAffineCoverGuardResynthesizeNative
import ResidualAffineCoverGuardLinearNative
import ResidualScopeGuardStarTriangleFreeRecognition

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift shift_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape Gadget gadget_exists)

set_option maxRecDepth 12000
set_option maxHeartbeats 800000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev O := encOption G

def quietFind (f : CNF Nat) : Option Equations :=
  if Encoding.shapeCheck f then none else find (shift f)

theorem quietFind_exact (f : CNF Nat) : quietFind f = find (shift f) := by
  cases checked : Encoding.shapeCheck f with
  | false => simp [quietFind,checked]
  | true =>
    have shape := ((Encoding.shapeCheck_exact f).mp checked).1
    simp [quietFind,checked,find_shift_none_triangle shape]

theorem quietFind_poly : ComputableInPolyTime quietFind C O :=
  Encoding.shapeCheck_poly.ite (const none) (find_poly.comp shift_poly)

def DeclinesBoth (f : CNF Nat) : Prop :=
  f.IsExactThreeDistinct ∧ AffineCoverGuard.runCNF f = none ∧ find (shift f) = none

def declinedSAT : Set (CNF Nat) := {f | DeclinesBoth f ∧ f.Satisfiable}

def image (g : Gadget) (f : CNF Nat) : CNF Nat := Linear.pad (Encoding.reduce g f)

theorem image_poly (g : Gadget) : ComputableInPolyTime (image g) C C :=
  Linear.pad_poly.comp (Encoding.reduce_poly g)

theorem image_exact (g : Gadget) (f : CNF Nat) :
    DeclinesBoth (image g f) ∧ ((image g f).Satisfiable ↔ f ∈ EUThreeSAT) := by
  have source := (Encoding.reduce_shape g f).1
  have shape := Linear.pad_triangle_shape source
  exact ⟨⟨CoveredPivot.Linear.exact_three shape.1,Linear.padded_stalls source.1,
    find_shift_none_triangle shape⟩,(Linear.pad_sat _).trans (Encoding.reduce_exact g f)⟩

private def checkDeclines (f : CNF Nat) : Bool :=
  EUThreeSAT.syntaxCheck f && (AffineCoverGuard.runCNF f == none) && (quietFind f == none)

private theorem checkDeclines_exact (f : CNF Nat) : checkDeclines f = true ↔ DeclinesBoth f := by
  simp only [checkDeclines,DeclinesBoth,Bool.and_eq_true,and_assoc,beq_iff_eq,
    EUThreeSAT.syntaxCheck_iff,quietFind_exact]

theorem both_npComplete : NPComplete C declinedSAT := by
  obtain ⟨g⟩ := gadget_exists
  have lower : NPHard C declinedSAT := EUThreeSAT_npHard.trans ⟨image g,image_poly g,fun f =>
    ((and_iff_right (image_exact g f).1).trans (image_exact g f).2).symm⟩
  have check : ComputableInPolyTime checkDeclines C encBool :=
    bool_and' (bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (beq AffineCoverGuard.runCNF_poly (const none)))
      (beq quietFind_poly (const none))
  have upper : PolyTimeReducible C C declinedSAT EUThreeSAT := by
    refine ⟨fun f => if checkDeclines f then f else ([[]] : CNF Nat),
      check.ite id' (const [[]]),?_⟩
    intro f
    change (DeclinesBoth f ∧ f.Satisfiable) ↔ (if checkDeclines f then f else [[]]) ∈ EUThreeSAT
    cases checked : checkDeclines f with
    | true =>
      have ready := (checkDeclines_exact f).mp checked
      change (DeclinesBoth f ∧ f.Satisfiable) ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨ready,h.2⟩⟩
    | false =>
      have no : ¬ DeclinesBoth f := fun ready =>
        Bool.false_ne_true (checked.symm.trans ((checkDeclines_exact f).mpr ready))
      simp [no,EUThreeSAT,CNF.IsExactThreeDistinct,Clause.IsExactThreeDistinct]
  exact ⟨upper.mem_NP EUThreeSAT_npComplete.1,lower⟩

theorem unsatisfiable_declines_both :
    ∃ f : CNF Nat,Shape f ∧ DeclinesBoth f ∧ ¬ f.Satisfiable := by
  obtain ⟨f,linear,triangle,dead⟩ := Witness.exists_unsat
  have shape := Linear.pad_triangle_shape ⟨linear,triangle⟩
  exact ⟨Linear.pad f,shape,
    ⟨CoveredPivot.Linear.exact_three shape.1,Linear.padded_stalls linear,find_shift_none_triangle shape⟩,
    fun live => dead ((Linear.pad_sat f).mp live)⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
