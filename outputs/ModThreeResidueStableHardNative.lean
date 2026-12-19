import ModThreeResidueStableHardLimit
import ModThreeResidueDenseNative

/-! The hardness reduction emits sparse cells in binary and never has
to materialize the dense coefficient matrix. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseCode (width count)

set_option maxHeartbeats 1750000
set_option maxRecDepth 21300
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encElem
private abbrev Q := ResidueReadouts.encInput
private abbrev A := encPair U B
private abbrev As := encList A
private abbrev P := ResiduePairs.encEntry
private abbrev T := ResiduePairs.encBan
private abbrev CE := encCell
private abbrev CS := encList CE
private abbrev C := encList (encList (encPair N B))

private theorem cell_mk_poly :
    ComputableInPolyTime (fun a : Nat × Nat × Nat × F => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩ : Cell))
      (encPair N (encPair N (encPair N E))) CE := by fun_prop

theorem addresses_poly : ComputableInPolyTime addresses Q As := by
  let spot := snd Q U
  let first := spot.prod (const (encOut := B) false)
  let second := spot.prod (const (encOut := B) true)
  have body : ComputableInPolyTime (fun a : ResidueReadouts.Input × Nat => [(a.2,false),(a.2,true)])
      (encPair Q U) As := cons' first (cons' second (const []))
  exact flatMapWithInput (encIn := Q) (encA := U) (encB := A)
    (f := fun (_ : ResidueReadouts.Input) j => [(j,false),(j,true)])
    (unary_range' DenseCode.count_poly) body

private theorem endpoint_poly :
    ComputableInPolyTime (fun a : ResidueReadouts.Input × Address => endpoint a.1 a.2) (encPair Q A) P := by
  let tag := snd Q A
  let read := DenseCode.job_poly.comp ((fst Q A).prod tag.fst')
  exact tag.snd'.ite read.snd' read.fst'

attribute [local irreducible] endpoint in
private theorem cell_poly :
    ComputableInPolyTime (fun a : ResidueReadouts.Input × Address => cell a.1 a.2) (encPair Q A) CE := by
  let src := fst Q A
  let p := endpoint_poly
  let name := src.prod p.fst'
  let x := DenseCode.left_poly.comp name
  let y := DenseCode.right_poly.comp name
  let z := unary_to_binary.comp (snd Q A).fst'
  exact cell_mk_poly.comp (x.prod (y.prod (z.prod p.snd')))

attribute [local irreducible] cell addresses in
theorem cells_poly : ComputableInPolyTime cells Q CS :=
  mapWith cell_poly id' addresses_poly

theorem graph_cells_poly : ComputableInPolyTime graphCells encGraph CS :=
  cells_poly.comp Hard.encode_poly

private theorem filler_poly : ComputableInPolyTime filler N CE := by
  let d := id' (encIn := N)
  exact cell_mk_poly.comp (d.prod ((binary_add' d (const 1)).prod
    ((binary_add' d (const 2)).prod (const (encOut := E) 0))))

attribute [local irreducible] cells filler in
theorem padded_cells_poly : ComputableInPolyTime paddedCells Q CS := by
  let f := filler_poly.comp (unary_to_binary.comp DenseCode.width_poly)
  exact listAppend' cells_poly (cons' f (const []))

theorem padded_graph_poly : ComputableInPolyTime paddedGraph encGraph CS :=
  padded_cells_poly.comp Hard.encode_poly

attribute [local irreducible] paddedGraph assemble width Hard.encode in
theorem assembled_graph_poly :
    ComputableInPolyTime (fun g : Graph => assemble (width (Hard.encode g)+3) (paddedGraph g))
      encGraph C := by
  have size : ComputableInPolyTime (fun g : Graph => width (Hard.encode g)) encGraph N :=
    unary_to_binary.comp (DenseCode.width_poly.comp Hard.encode_poly)
  have args : ComputableInPolyTime (fun g : Graph => (width (Hard.encode g)+3,paddedGraph g))
      encGraph (encPair N CS) := (binary_add' size (const 3)).prod padded_graph_poly
  exact assemble_poly.comp args

def Language : Set (List Cell) := {cs | Stalls cs ∧ ∃ a : Nat → Bool,Alias.Models cs a}

theorem stalled_reduction : PolyTimeReducible encGraph CS ThreeColoring Language := by
  exact ⟨paddedGraph,padded_graph_poly,fun g =>
    ⟨fun yes => ⟨padded_graph_stalls g,(padded_graph_exact g).mpr yes⟩,
      fun found => (padded_graph_exact g).mp found.2⟩⟩

theorem stalled_npHard : NPHard CS Language := ThreeColoring_npHard.trans stalled_reduction

theorem P_eq_NP_of_stalled (d : List Cell → Bool) (cost : ComputableInPolyTime d CS B)
    (correct : ∀ cs,Stalls cs → (d cs = true ↔ ∃ a : Nat → Bool,Alias.Models cs a))
    {α : Type} (enc : α ↪ List Bool) : Cslib.Complexity.P enc = NP enc :=
  ThreeColoring_npComplete.P_eq_NP_of_mem_P
    ⟨d ∘ paddedGraph,cost.comp padded_graph_poly,
      fun g => ((correct _ (padded_graph_stalls g)).trans (padded_graph_exact g)).symm⟩ enc

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard
