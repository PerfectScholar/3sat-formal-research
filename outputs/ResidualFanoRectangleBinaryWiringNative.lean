import ResidualFanoRectangleBinaryWiring

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Projection (packet)

set_option maxHeartbeats 2350000
set_option maxRecDepth 8000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair N L
private abbrev Tag := encPair R U
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)

private theorem slot_poly (j : Fin 7) : ComputableInPolyTime (slot · j) N N := by
  exact binary_add' (binary_add' (binary_mul' (const 14) id') (const (2*j.val))) (const 1)

private theorem layout_poly : ComputableInPolyTime layout N S :=
  ((slot_poly 0).prod ((slot_poly 1).prod (slot_poly 2))).prod
    ((slot_poly 3).prod ((slot_poly 4).prod ((slot_poly 5).prod (slot_poly 6))))

private theorem wire_poly : ComputableInPolyTime (fun q : Nat × Literal Nat => wire q.1 q.2) Q C := by
  let u := fst N L
  let l := snd N L
  let v := binary_mul' (const 2) l.fst'
  let flipped := bool_not.comp l.snd'
  let first := cons' (u.prod (const false)) (cons' (v.prod (bool_not.comp flipped)) (const []))
  let second := cons' (u.prod (const true)) (cons' (v.prod flipped) (const []))
  exact cons' first (cons' second (const (encOut := C) []))

theorem wiresAt_poly (third : Fin 7) : ComputableInPolyTime (wiresAt third) Tag C := by
  let i := unary_to_binary.comp (snd R U)
  have build (j : Fin 7) (k : Nat) : ComputableInPolyTime
      (fun q : Clause Nat × Nat => wire (slot q.2 j) (literalAt q.1 k)) Tag C :=
    wire_poly.comp (((slot_poly j).comp i).prod ((EUThreeSAT.computableInPolyTime_literalAt k).comp (fst R U)))
  exact listAppend' (listAppend' (build 0 0) (build 1 1)) (build third 2)

theorem wires_poly : ComputableInPolyTime wires Tag C := wiresAt_poly 4

theorem exteriorAt_poly (third : Fin 7) : ComputableInPolyTime (exteriorAt third) C C :=
  (NAE.listFlatMap_poly (wiresAt_poly third)).comp (zipIdx R)

theorem exterior_poly : ComputableInPolyTime exterior C C := exteriorAt_poly 4

theorem packets_poly : ComputableInPolyTime packets C (encList S) :=
  (map (layout_poly.comp unary_to_binary)).comp (unary_range' (length_list R))

theorem encodeAt_poly (third : Fin 7) : ComputableInPolyTime (encodeAt third) C C :=
  listAppend' (exteriorAt_poly third) ((NAE.listFlatMap_poly Projection.packet_poly).comp packets_poly)

theorem encode_poly : ComputableInPolyTime encode C C := encodeAt_poly 4

theorem image_poly : ComputableInPolyTime image C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite encode_poly (const (encode rejectionSource))

theorem wired_reduction : PolyTimeReducible C C NAEEUThreeSAT {f | Wired f ∧ f.Satisfiable} :=
  ⟨image,image_poly,fun f => ⟨fun yes => ⟨image_wired f,(image_exact f).mpr yes⟩,
    fun yes => (image_exact f).mp yes.2⟩⟩

theorem wired_npHard : NPHard C {f | Wired f ∧ f.Satisfiable} :=
  NAEEUThreeSAT_npHard.trans wired_reduction

theorem P_eq_NP_if_wired_solver (solver : CNF Nat → Bool)
    (runtime : ComputableInPolyTime solver C B)
    (correct : ∀ f,Wired f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P (mem_P.mpr
    ⟨solver ∘ image,runtime.comp image_poly,
      fun f => ((correct _ (image_wired f)).trans (image_exact f)).symm⟩) enc

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring
