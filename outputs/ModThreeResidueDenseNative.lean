import ModThreeResidueDenseExact

/-! The dense reduction runs in deterministic polynomial bit time.
Endpoints stay in binary even on malformed packet inputs. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ResiduePairs (Entry Ban)
open Peel (Accepts)
open ResidueLayout (scan pivots)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encElem
private abbrev W := encWord
private abbrev B := encBool
private abbrev R := encRow
private abbrev S := encSystem
private abbrev T := ResiduePairs.encBan
private abbrev P := ResiduePairs.encEntry
private abbrev Ts := encList T
private abbrev Q := ResidueReadouts.encInput
private abbrev I := encPair U S

set_option maxHeartbeats 4900000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private theorem jobs_poly : ComputableInPolyTime jobs Q Ts := by
  let packets := snd (encList W) Ts
  exact listAppend' packets (listAppend' packets packets)

theorem count_poly : ComputableInPolyTime count Q U :=
  (length_list T).comp jobs_poly

theorem width_poly : ComputableInPolyTime width Q U := by
  let blocks := (length_list W).comp (fst (encList W) Ts)
  let both := unary_add.comp (blocks.prod blocks)
  exact (unary_add.comp (count_poly.prod both)).of_enc_eq (fun q => by simp [width,two_mul])

theorem left_poly :
    ComputableInPolyTime (fun p : ResidueReadouts.Input × Nat => left p.1 p.2) (encPair Q N) N := by
  let start := unary_to_binary.comp (count_poly.comp (fst Q N))
  let v := snd Q N
  let two := binary_add.comp (v.prod v)
  exact (binary_add.comp (start.prod two)).of_enc_eq (fun p => by simp [left,two_mul])

theorem right_poly :
    ComputableInPolyTime (fun p : ResidueReadouts.Input × Nat => right p.1 p.2) (encPair Q N) N :=
  binary_add.comp (left_poly.prod (const 1))

private theorem word_poly :
    ComputableInPolyTime (fun p : ResidueReadouts.Input × Nat => word p.1 p.2) (encPair Q N) W := by
  let A := encPair Q N
  let arg := fst A U
  let i := unary_to_binary.comp (snd A U)
  let leftMatch := beq (left_poly.comp arg) i
  let rightMatch := beq (right_poly.comp arg) i
  exact mapWithInput (f := fun (p : ResidueReadouts.Input × Nat) i =>
    if left p.1 p.2 == i || right p.1 p.2 == i then (1 : F) else 0)
    (unary_range' (width_poly.comp (fst Q N)))
    ((bool_or' leftMatch rightMatch).ite (const (encOut := E) 1) (const 0))

private theorem atom_poly :
    ComputableInPolyTime (fun p : (ResidueReadouts.Input × Nat) × Entry => atom p.1.1 p.1.2 p.2)
      (encPair (encPair Q U) P) R := by
  let arg := fst (encPair Q U) P
  let entry := snd (encPair Q U) P
  let ws := word_poly.comp (arg.fst'.prod entry.fst')
  let set := listSetWithInput E ws arg.snd' (const 1)
  have shift : ComputableInPolyTime (fun c : F => c-2) E E := .of_finite _
  exact rowMk_poly.comp (set.prod (shift.comp entry.snd'))

theorem job_poly :
    ComputableInPolyTime (fun p : ResidueReadouts.Input × Nat => job p.1 p.2) (encPair Q U) T :=
  listGetDWithInput (jobs_poly.comp (fst Q U)) (snd Q U) ((0,0),(0,0))

private theorem bundle_poly :
    ComputableInPolyTime (fun p : ResidueReadouts.Input × Nat => bundle p.1 p.2) (encPair Q U) S := by
  let A := encPair Q U
  let src := fst A T
  let b := snd A T
  let fstRow := atom_poly.comp (src.prod b.fst')
  let sndRow := atom_poly.comp (src.prod b.snd')
  exact (cons' fstRow (cons' sndRow (const []))).comp (id'.prod job_poly)

theorem dense_poly : ComputableInPolyTime dense Q S :=
  flatMapWithInput (encIn := Q) (encA := U) (encB := R)
    (f := fun (q : ResidueReadouts.Input) j => bundle q j) (unary_range' count_poly) bundle_poly

theorem board_poly : ComputableInPolyTime board Q I :=
  width_poly.prod dense_poly

theorem encodeGraph_poly : ComputableInPolyTime encodeGraph encGraph I :=
  board_poly.comp Hard.encode_poly

/-- Both existing layout finders succeed, and valid selections have identical membership. -/
def Recognized (p : Nat × System) : Prop :=
  (scan p.1 p.2).isSome = true ∧ (ResidueLayout.Selection.select p.1 p.2).isSome = true ∧
  ∀ js,ResidueLayout.Selection.Valid p.1 p.2 js → ∀ j,j ∈ js ↔ j ∈ pivots p.1 p.2

def Language : Set (Nat × System) := {p | Width p.1 p.2 ∧ Recognized p ∧ Accepts p.1 p.2}

theorem encodeGraph_recognized (g : Graph) : Recognized (encodeGraph g) := by
  have good := graph_supported g
  exact ⟨scan_found good,selection_found good,fun _ valid j => selection_forced good valid j⟩

theorem recognized_reduction : PolyTimeReducible encGraph I ThreeColoring Language := by
  refine ⟨encodeGraph,encodeGraph_poly,fun g => ?_⟩
  exact ⟨fun h => ⟨dense_width _,encodeGraph_recognized g,(encodeGraph_exact g).mpr h⟩,
    fun h => (encodeGraph_exact g).mp h.2.2⟩

theorem recognized_npHard : NPHard I Language :=
  ThreeColoring_npHard.trans recognized_reduction

/-- A total polynomial-time decider correct on the recognized dense inputs
would already decide 3-colouring in polynomial time. -/
theorem P_eq_NP_of_recognized (d : Nat × System → Bool) (cost : ComputableInPolyTime d I B)
    (valid : ∀ p,Width p.1 p.2 → Recognized p → (d p = true ↔ Accepts p.1 p.2))
    {α : Type} (enc : α ↪ List Bool) : Cslib.Complexity.P enc = NP enc :=
  ThreeColoring_npComplete.P_eq_NP_of_mem_P
    ⟨d ∘ encodeGraph,cost.comp encodeGraph_poly,
      fun g => ((valid (encodeGraph g) (dense_width _) (encodeGraph_recognized g)).trans
        (encodeGraph_exact g)).symm⟩ enc

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode
