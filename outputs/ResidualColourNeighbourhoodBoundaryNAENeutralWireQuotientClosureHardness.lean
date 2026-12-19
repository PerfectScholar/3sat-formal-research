import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientClosureNative
import ResidualLinearPacketCycleHardnessNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.LiteralSelector.NAEMotif (neg sameRow)
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket

set_option maxRecDepth 18500
set_option maxHeartbeats 2200000

theorem positive_no_edges {f : Formula} (positive : OneSAT.positiveCheck f = true) : edges f = [] := by
  have pos := (OneSAT.positiveCheck_iff f).mp positive
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  obtain ⟨t,fromFilter,_⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨fromRows,checks⟩ := List.mem_filter.mp fromFilter
  obtain ⟨r,src,placed⟩ := List.mem_flatMap.mp fromRows
  have basePositive (l : Lit) (seen : l ∈ baseRow t) : l.2 = true :=
    pos r src l ((view_perm placed).mem_iff.mp seen)
  have first : t.1.2 = true := basePositive _ (by simp [baseRow])
  have last : t.2.2.2 = true := basePositive _ (by simp [baseRow])
  obtain ⟨s,mate,matching⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp checks).2
  have chosen : sameRow s (mateRow t) = true ∨ sameRow s ((mateRow t).map neg) = true := by
    simpa using matching
  have member {l : Lit} {row : Row} (match' : sameRow s row = true) (has : l ∈ row) : l ∈ s :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp match').1 l has)
  rcases chosen with plain | complemented
  · have contradiction' := pos s mate _ (member plain (by simp [mateRow] : neg t.2.2 ∈ mateRow t))
    simp [neg,last] at contradiction'
  · have contradiction' := pos s mate _ (member complemented
      (List.mem_map_of_mem (f := neg) (by simp [mateRow] : t.1 ∈ mateRow t)))
    simp [neg,first] at contradiction'

theorem close_fixed_iff {f : Formula} (shape : f.IsExactThreeDistinct) : close f = f ↔ edges f = [] := by
  constructor
  · intro fixed
    simpa only [fixed] using close_terminal f
  · intro noEdges
    have distinct : DistinctNames f := fun r used => (shape r used).2
    rw [close,JointFixed.normalize_unique distinct,Function.iterate_fixed (prepare_fixed_of_empty distinct noEdges)]

def terminalFlag (f : Formula) : Bool := EUThreeSAT.syntaxCheck f && (edges f).isEmpty

def TerminalLanguage : Set Formula := {f | f.IsExactThreeDistinct ∧ edges f = [] ∧ f.NAESatisfiable}

private theorem terminal_flag_exact (f : Formula) : terminalFlag f = true ↔ f.IsExactThreeDistinct ∧ edges f = [] := by
  simp [terminalFlag,EUThreeSAT.syntaxCheck_iff]

private theorem terminal_flag_poly : ComputableInPolyTime terminalFlag encCNF encBool :=
  bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck ((listIsEmpty' ParityReach.encEdge).comp edges_poly)

def terminalImage (f : Formula) : Formula := Hardness.source NAE.PairedPivot.fanoWire f

theorem terminal_image_positive (f : Formula) : OneSAT.positiveCheck (terminalImage f) = true := by
  unfold terminalImage Hardness.source
  split <;> exact Hardness.normalize_positive _

theorem terminal_image_linear (f : Formula) : SourceLinear (terminalImage f) := Hardness.source_linear _ _

theorem terminal_image_fixed (f : Formula) : close (terminalImage f) = terminalImage f :=
  (close_fixed_iff (Hardness.source_shape _ _)).mpr (positive_no_edges (terminal_image_positive f))

theorem terminal_image_poly : ComputableInPolyTime terminalImage encCNF encCNF := Hardness.source_poly _

theorem terminal_npComplete : NPComplete encCNF TerminalLanguage := by
  constructor
  · apply mem_NP_of_guard terminal_flag_poly NAESAT.mem_NP
    intro f
    change (f.IsExactThreeDistinct ∧ edges f = [] ∧ f.NAESatisfiable) ↔
      (terminalFlag f = true ∧ f.NAESatisfiable)
    rw [terminal_flag_exact,and_assoc]
  · apply PositiveOneInExactThreeSAT_npComplete.2.trans
    refine ⟨terminalImage,terminal_image_poly,fun f => ?_⟩
    change f ∈ PositiveOneInExactThreeSAT ↔ (terminalImage f).IsExactThreeDistinct ∧
      edges (terminalImage f) = [] ∧ (terminalImage f).NAESatisfiable
    have shape : (terminalImage f).IsExactThreeDistinct := Hardness.source_shape _ _
    have noEdges := positive_no_edges (terminal_image_positive f)
    have models : (terminalImage f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT := Hardness.source_exact _ _
    exact ⟨fun yes => ⟨shape,noEdges,models.mpr yes⟩,fun yes => models.mp yes.2.2⟩

#print axioms positive_no_edges
#print axioms close_fixed_iff
#print axioms terminal_image_linear
#print axioms terminal_image_fixed
#print axioms terminal_npComplete

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure
