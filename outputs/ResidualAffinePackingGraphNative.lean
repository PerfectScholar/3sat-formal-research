import ResidualAffinePackingGraph

namespace CanonicalResidual.AffineBinaryCover.PackingThreshold.GraphPacking

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open CanonicalResidual.SeedAutarky.OmissionGraph (simpleEdges)

set_option maxHeartbeats 2800000
set_option maxRecDepth 13000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev G := XORSAT.encoding
private abbrev Ns := encList N

theorem vertexName_poly : ComputableInPolyTime vertexName N N :=
  binary_mul' (const (encOut := N) 2) id'

theorem edgeName_poly : ComputableInPolyTime edgeName E N :=
  binary_add' (binary_mul' (const 2) (binary_pair' (fst N N) (snd N N))) (const 1)

theorem vertexRow_poly : ComputableInPolyTime vertexRow N encEqn := by
  let vars := cons' vertexName_poly (cons' vertexName_poly (const (encOut := Ns) []))
  exact encAffineEquation_mk_polyTime N vars (const (encOut := B) false)

theorem edgeRow_poly : ComputableInPolyTime edgeRow E encEqn := by
  let a := vertexName_poly.comp (fst N N)
  let b := vertexName_poly.comp (snd N N)
  let vars := cons' edgeName_poly (cons' a (cons' b (const (encOut := Ns) [])))
  exact encAffineEquation_mk_polyTime N vars (const (encOut := B) false)

theorem board_poly : ComputableInPolyTime board encGraph G := by
  have vertices : ComputableInPolyTime Graph.vertices encGraph Ns := by fun_prop
  have noLoop : ComputableInPolyTime (fun e : Edge => e.1 != e.2) E B :=
    bne (fst N N) (snd N N)
  have edges : ComputableInPolyTime simpleEdges encGraph (encList E) :=
    (filter noLoop).comp VertexCover.computableInPolyTime_declaredEdges
  exact listAppend' ((map vertexRow_poly).comp vertices) ((map edgeRow_poly).comp edges)

theorem reduce_poly : ComputableInPolyTime reduce encIndependentSetInstance encInput := by
  have g : ComputableInPolyTime IndependentSetInstance.graph encIndependentSetInstance encGraph := by fun_prop
  have m : ComputableInPolyTime IndependentSetInstance.m encIndependentSetInstance N := by fun_prop
  exact (board_poly.comp g).prod m

theorem packing_npHard : NPHard encInput Packing :=
  IndependentSet_npHard.trans ⟨reduce,reduce_poly,fun x => (reduce_exact x).symm⟩

def WidthThree : Set Input :=
  {x | x ∈ Packing ∧ ∀ r ∈ x.1, r.vars.length ≤ 3}

theorem widthThree_exact (x : IndependentSetInstance) :
    reduce x ∈ WidthThree ↔ x ∈ IndependentSet :=
  ⟨fun h => (reduce_exact x).mp h.1,fun h => ⟨(reduce_exact x).mpr h,board_width x.graph⟩⟩

theorem widthThree_npHard : NPHard encInput WidthThree :=
  IndependentSet_npHard.trans ⟨reduce,reduce_poly,fun x => (widthThree_exact x).symm⟩

end CanonicalResidual.AffineBinaryCover.PackingThreshold.GraphPacking
