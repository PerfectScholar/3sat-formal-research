import ResidualColourNeighbourhoodBoundaryNAEGraphStall
import ResidualColourNeighbourhoodBoundaryNAEImageNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open CanonicalResidual.PinSummary.ExteriorScope
open ColourApexFold (Graph Edge Colourable)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev S := encPair H V
private abbrev K := encList S
private abbrev C := encCNF
private abbrev ClauseEncoding := encClause N
private abbrev Position := encPair ClauseEncoding encUnary
private abbrev CoveredEncoding := encPair H K

private theorem name_poly : ComputableInPolyTime (fun p : Nat × Nat => name p.1 p.2) E N := by
  let i := fst N N
  let x := snd N N
  let guard := decide_eq' (binary_mod' x (const 3)) (const 2)
  let slot := binary_add' (binary_add' (const 4) (binary_mul' (const 6) i)) (binary_div' x (const 3))
  exact (guard.ite (binary_add' (binary_mul' (const 3) slot) (const 2)) x).of_enc_eq
    (fun p => by simp [name])

private theorem relabel_poly :
    ComputableInPolyTime (fun p : Nat × Site => relabel (name p.1) p.2) (encPair N S) S := by
  let i := (fst N S).comp (fst (encPair N S) N)
  let v := snd (encPair N S) N
  have rename : ComputableInPolyTime (fun p : (Nat × Site) × Nat => name p.1.1 p.2)
      (encPair (encPair N S) N) N := name_poly.comp (i.prod v)
  let j := (fst N S).comp (fst (encPair N S) E)
  let e := snd (encPair N S) E
  let edge := (name_poly.comp (j.prod e.fst')).prod (name_poly.comp (j.prod e.snd'))
  let site := snd N S
  let vertices := mapWithInput (f := fun (p : Nat × Site) v => name p.1 v) site.fst'.fst' rename
  let edges := mapWithInput (f := fun (p : Nat × Site) e => onEdge (name p.1) e) site.fst'.snd' edge
  let boundary := mapWithInput (f := fun (p : Nat × Site) v => name p.1 v) site.snd' rename
  exact (vertices.prod edges).prod boundary

private theorem private_triangle_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => privateTriangle p.2 p.1) Position S := by
  let index := unary_to_binary.comp (snd ClauseEncoding encUnary)
  let site := (triangle_site_poly.comp clause_ports_poly).comp (fst ClauseEncoding encUnary)
  exact relabel_poly.comp (index.prod site)

private theorem reference_poly : ComputableInPolyTime reference V S := by
  let portEdges : ComputableInPolyTime (fun ns : List Nat => ns.map (fun x => (2,x))) V Es :=
    map ((const (encIn := N) (encOut := N) 2).prod id')
  let vertices := listAppend' (const (encIn := V) (encOut := V) [2,5]) id'
  let edges := cons' (const (encIn := V) (encOut := E) (2,5)) portEdges
  exact (vertices.prod edges).prod id'

theorem bank_poly : ComputableInPolyTime bank C K := by
  let ref := reference_poly.comp source_palette_poly
  let palette := palette_poly.comp source_palette_poly
  let wires := (map source_wire_poly).comp (CNF.computableInPolyTime_distinctVars N)
  let triangles := (map private_triangle_poly).comp (zipIdx ClauseEncoding)
  exact cons' ref (cons' palette (listAppend' wires triangles))

theorem graph_poly : ComputableInPolyTime graph K H := by
  let site := snd K S
  let vertices := flatMapWithInput (f := fun (_ : Bank) (s : Site) => s.1.1) id' site.fst'.fst'
  let edges := flatMapWithInput (f := fun (_ : Bank) (s : Site) => s.1.2) id' site.fst'.snd'
  exact vertices.prod edges

def packed (f : CNF Nat) : Graph × Bank := (graph (bank f),bank f)

theorem packed_poly : ComputableInPolyTime packed C CoveredEncoding :=
  (graph_poly.comp bank_poly).prod bank_poly

def route (f : CNF Nat) : Graph × Bank :=
  if EUThreeSAT.syntaxCheck f then
    if f.isEmpty then packed positiveSample else packed f
  else packed negativeSample

theorem route_poly : ComputableInPolyTime route C CoveredEncoding :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    ((listIsEmpty' ClauseEncoding).ite (const (packed positiveSample)) packed_poly)
    (const (packed negativeSample))

theorem route_lands_in_covered_pending (f : CNF Nat) :
    SiteCover (route f).1 (route f).2 ∧ Join.solve (route f).2 = none ∧
      (Colourable (route f).1 3 ↔ f ∈ NAEEUThreeSAT) := by
  obtain ⟨yes,no,yesPending,noPending⟩ := covered_matched_replays
  unfold route
  by_cases valid : EUThreeSAT.syntaxCheck f = true
  · rw [ite_eq_left valid]
    have width := (EUThreeSAT.syntaxCheck_iff f).mp valid
    by_cases empty : f = []
    · subst f
      change SiteCover (graph (bank positiveSample)) (bank positiveSample) ∧
        Join.solve (bank positiveSample) = none ∧
        (Colourable (graph (bank positiveSample)) 3 ↔ ([] : CNF Nat) ∈ NAEEUThreeSAT)
      have sat : CNF.NAESatisfiable ([] : CNF Nat) := ⟨fun _ => false,rfl⟩
      exact ⟨actual_site_cover _,yesPending,iff_of_true yes ⟨width,sat⟩⟩
    · rw [ite_eq_right (fun e : f.isEmpty = true => empty (List.isEmpty_iff.mp e))]
      exact ⟨actual_site_cover _,covered_join_stays_undecided width empty,
        (graph_exact width).trans ⟨fun sat => ⟨width,sat⟩,And.right⟩⟩
  · rw [ite_eq_right valid]
    exact ⟨actual_site_cover _,noPending,iff_of_false no (fun h => valid ((EUThreeSAT.syntaxCheck_iff f).mpr h.1))⟩

def PendingColourable : Set (Graph × Bank) :=
  {p | SiteCover p.1 p.2 ∧ Join.solve p.2 = none ∧ Colourable p.1 3}

theorem covered_pending_npHard : NPHard CoveredEncoding PendingColourable :=
  NAEEUThreeSAT_npHard.trans ⟨route,route_poly,fun f => by
    obtain ⟨cover,pending,same⟩ := route_lands_in_covered_pending f
    exact ⟨fun source => ⟨cover,pending,same.mpr source⟩,fun target => same.mp target.2.2⟩⟩

theorem P_eq_NP_if_decides_covered_pending (fallback : Graph × Bank → Bool)
    (time : ComputableInPolyTime fallback CoveredEncoding B)
    (correct : ∀ p : Graph × Bank, SiteCover p.1 p.2 → Join.solve p.2 = none →
      (fallback p = true ↔ Colourable p.1 3))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  have decides : NAEEUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => fallback (route f),time.comp route_poly,fun f => ?_⟩
    obtain ⟨cover,pending,same⟩ := route_lands_in_covered_pending f
    exact same.symm.trans (correct _ cover pending).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decides enc

#print axioms bank_poly
#print axioms packed_poly
#print axioms route_poly
#print axioms route_lands_in_covered_pending
#print axioms covered_pending_npHard
#print axioms P_eq_NP_if_decides_covered_pending

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage
