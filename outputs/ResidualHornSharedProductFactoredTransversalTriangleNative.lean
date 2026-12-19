import ResidualHornSharedProductFactoredTransversalTriangleFixed
import ResidualHornSharedProductFactoredTransversalNative
import ResidualHornSharedProductFactoredNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedJoinHardness (Frames Joint encFrames)

set_option maxRecDepth 19000
set_option maxHeartbeats 3600000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev KG := encPair (encList N) AffineRows.encSystem

private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun i => slot i j) U N :=
  binary_add' (binary_mul' (const (encOut := N) 3) unary_to_binary) (const j)

private theorem edge_poly (j k : Nat) : ComputableInPolyTime (fun i => edge (slot i j) (slot i k)) U R :=
  cons' ((slot_poly j).prod (const (encOut := B) false))
    (cons' ((slot_poly k).prod (const (encOut := B) false)) (const []))

theorem local_rows_poly : ComputableInPolyTime (fun f => edgeRows (localEdges f)) C C := by
  let groups := unary_range' (unary_succ.comp (length_list R))
  let packet := cons' (edge_poly 0 1) (cons' (edge_poly 0 2) (cons' (edge_poly 1 2) (const [])))
  have enumerated := flatMapWithInput (f := fun (_ : CNF Nat) i => edgeRows (triangle i))
    groups (packet.comp (snd C U))
  exact enumerated.of_enc_eq (fun f => by simp [edgeRows,localEdges,List.map_flatMap]; rfl)

theorem encode_poly : ComputableInPolyTime encode C encFrames :=
  ((listAppend' local_rows_poly (conflicts_poly.comp marks_poly)).prod board_poly).of_enc_eq
    (fun f => congrArg encFrames (show _ = _ from Prod.ext (ordinary_eq f) rfl))

theorem graph_count_comparison (f : CNF Nat) : (graph f).length = (Fans.packed f).length + 1 := by
  have triangles (ns : List Nat) : (ns.flatMap triangle).length = 3*ns.length := by
    induction ns with
    | nil => rfl
    | cons i ns ih => simp [triangle,ih,Nat.mul_succ]
  have packets (ps : List Entry) : (ps.flatMap packet).length = 3*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [packet,ih,Nat.mul_succ]
  have localCount : (localEdges f).length = 3*(f.length+1) := by
    simpa [localEdges] using triangles (List.range (f.length+1))
  have marksCount : (marks f).length = 3*f.length := by
    simpa [marks] using packets f.zipIdx
  simp [graph,Fans.packed,localCount,marksCount]
  omega

theorem reduction_to_grouped_fixed :
    ∃ build : CNF Nat → Frames, ComputableInPolyTime build C encFrames ∧
      ∀ f, Thin (build f).1 ∧ Fixed (build f) ∧ (Joint (build f) ↔ f ∈ ThreeSAT) := by
  obtain ⟨prepare,cost,correct⟩ := AffineEmptyThreeEncoding.threeSAT_promised_reduction
  refine ⟨encode ∘ prepare,encode_poly.comp cost,fun f => ?_⟩
  have input := correct f
  have width : ∀ r ∈ prepare f,r.length = 3 := by
    intro r hr
    obtain ⟨a,b,c,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (input.1 r hr)
    rfl
  exact ⟨thin _,encode_fixed input.1,(encode_exact width).trans input.2.2⟩

theorem P_eq_NP_of_grouped_fixed_solver (d : Frames → Bool)
    (time : ComputableInPolyTime d encFrames B)
    (correct : ∀ p, Thin p.1 → Fixed p → (d p = true ↔ Joint p))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  obtain ⟨build,cost,spec⟩ := reduction_to_grouped_fixed
  have polynomial : ThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨d ∘ build,time.comp cost,fun f => ?_⟩
    obtain ⟨small,fixed,on⟩ := spec f
    exact ((correct _ small fixed).trans on).symm
  exact ThreeSAT_npComplete.P_eq_NP_of_mem_P polynomial enc

theorem P_eq_NP_of_grouped_fixed_kernel_solver (d : Coordinates.Kernel → Bool)
    (time : ComputableInPolyTime d KG B)
    (correct : ∀ p, Thin p.1 → Fixed p →
      (d (makeKernel p) = true ↔ Coordinates.RealModel (makeKernel p)))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_grouped_fixed_solver (d ∘ makeKernel) (time.comp kernel_poly)
    (fun p small fixed => (correct p small fixed).trans (kernel_exact small)) enc

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle
