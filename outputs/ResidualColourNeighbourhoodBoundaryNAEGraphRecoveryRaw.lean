import ResidualColourNeighbourhoodBoundaryNAEGraphRecoveryNative
import ResidualColourNeighbourhoodBoundaryNAEGraphRecoveryControls
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRawNative
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourArticulationNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Edge)
open ColourApexFold.SquareParityPadding (Scoped Loopless)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private theorem canonical_scoped (f : CNF Nat) : Scoped (graph (bank f)) := by
  intro edge used
  have cover := actual_site_cover f
  obtain ⟨p,hp,edgeIn⟩ := cover.covers edge used
  obtain ⟨u,v⟩ := (cover.legal p hp).1 edge edgeIn
  exact ⟨cover.names p hp u,cover.names p hp v⟩

private theorem triangle_incident (p : Triple) {x : Nat} (used : x ∈ (triangleSite p).1.1) :
    ∃ e ∈ (triangleSite p).1.2, e.1 = x ∨ e.2 = x := by
  rcases List.mem_append.mp used with port | privateName
  · simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at port
    rcases port with rfl | rfl | rfl
    · exact ⟨(2,p.1),by simp [triangleSite],Or.inr rfl⟩
    · exact ⟨(5,p.2.1),by simp [triangleSite],Or.inr rfl⟩
    · exact ⟨(8,p.2.2),by simp [triangleSite],Or.inr rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at privateName
    rcases privateName with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(2,5),by simp [triangleSite],Or.inl rfl⟩
    · exact ⟨(5,8),by simp [triangleSite],Or.inl rfl⟩
    · exact ⟨(8,2),by simp [triangleSite],Or.inl rfl⟩
    · exact ⟨(2,11),by simp [triangleSite],Or.inr rfl⟩
    · exact ⟨(5,14),by simp [triangleSite],Or.inr rfl⟩
    · exact ⟨(8,17),by simp [triangleSite],Or.inr rfl⟩

theorem canonical_incident (f : CNF Nat) : Incident (graph (bank f)) := by
  intro x used
  have cover := actual_site_cover f
  have referenceIn : reference (sourcePalette f) ∈ bank f := List.mem_cons_self
  have paletteLink (v : Nat) (hv : v ∈ sourcePalette f) :
      (2,v) ∈ (graph (bank f)).2 :=
    cover.edges _ referenceIn (List.mem_cons_of_mem _ (List.mem_map_of_mem hv))
  obtain ⟨p,hp,inSite⟩ := List.mem_flatMap.mp used
  rcases bank_origin hp with rfl | rfl | ⟨v,_,rfl⟩ | ⟨r,i,_,rfl⟩
  · rcases List.mem_append.mp inSite with apexOrLeaf | rail
    · have present := cover.edges _ referenceIn (show (2,5) ∈ (reference (sourcePalette f)).1.2 from List.mem_cons_self)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at apexOrLeaf
      rcases apexOrLeaf with rfl | rfl
      · exact ⟨(2,5),present,Or.inl rfl⟩
      · exact ⟨(2,5),present,Or.inr rfl⟩
    · exact ⟨(2,x),paletteLink x rail,Or.inr rfl⟩
  · exact ⟨(2,x),paletteLink x inSite,Or.inr rfl⟩
  · let e := (signedName (v,true),signedName (v,false))
    have present := cover.edges _ hp (show e ∈ (sourceWire v).1.2 from List.mem_cons_self)
    change x ∈ [e.1,e.2] at inSite
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inSite
    exact ⟨e,present,inSite.imp Eq.symm Eq.symm⟩
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inSite
    obtain ⟨e,he,left | right⟩ := triangle_incident (clausePorts r) hw
    · exact ⟨onEdge (name i) e,cover.edges _ hp (List.mem_map_of_mem he),Or.inl (congrArg (name i) left)⟩
    · exact ⟨onEdge (name i) e,cover.edges _ hp (List.mem_map_of_mem he),Or.inr (congrArg (name i) right)⟩

private theorem different_names (i : Nat) {x y : Nat} (same : name i x = name i y) : x = y := by
  by_cases hx : x%3 = 2 <;> by_cases hy : y%3 = 2 <;>
    simp only [name,hx,hy,ite_true,ite_false] at same <;> omega

private theorem triangle_loopless (r : Clause Nat) : Loopless (triangleSite (clausePorts r)).1 := by
  intro e used
  have first := clause_ports_safe r (clausePorts r).1 (by simp [ports])
  have second := clause_ports_safe r (clausePorts r).2.1 (by simp [ports])
  have third := clause_ports_safe r (clausePorts r).2.2 (by simp [ports])
  simp only [triangleSite,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact fun eq => first ((show 2 = (clausePorts r).1 from eq) ▸ (show 2%3 = 2 by decide))
  · exact fun eq => second ((show 5 = (clausePorts r).2.1 from eq) ▸ (show 5%3 = 2 by decide))
  · exact fun eq => third ((show 8 = (clausePorts r).2.2 from eq) ▸ (show 8%3 = 2 by decide))
  · decide
  · decide
  · decide

theorem canonical_loopless (f : CNF Nat) : Loopless (graph (bank f)) := by
  intro e used
  obtain ⟨p,hp,inside⟩ := (actual_site_cover f).covers e used
  rcases bank_origin hp with rfl | rfl | ⟨v,_,rfl⟩ | ⟨r,i,_,rfl⟩
  · rcases List.mem_cons.mp inside with rfl | rail
    · decide
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp rail
      exact fun eq => source_palette_ports hx ((show 2 = x from eq) ▸ (show 2%3 = 2 by decide))
  · exact (List.not_mem_nil inside).elim
  · obtain rfl := List.mem_singleton.mp inside
    change 3*v+0 ≠ 3*v+1
    omega
  · obtain ⟨old,edge,rfl⟩ := List.mem_map.mp inside
    exact fun eq => triangle_loopless r old edge (different_names i eq)

def solveCNF (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind solveGraph

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,result⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_graph_exact result).trans ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem raw_image_replay {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    solveCNF (rawColourQuery (graph (bank f))) = solveSource f := by
  let g := graph (bank f)
  have read : readColourGraph (paritySource (rawColourQuery g)) = some (g.1.dedup,g.2) := by
    rw [raw_colour_source_exact (canonical_incident f)]
    exact read_colour_recovers (canonical_scoped f) (canonical_loopless f)
  have same : SameGraph (g.1.dedup,g.2) g :=
    ⟨fun _ => List.mem_dedup,fun _ _ => rfl⟩
  have rebuilt := recover_exact.mpr ⟨width,same⟩
  simp [solveCNF,read,g,solveGraph,rebuilt]

theorem raw_decides_of_common {f : CNF Nat} (width : f.IsExactThreeDistinct) {v : Nat}
    (common : shares f v = true) : ∃ answer, solveCNF (rawColourQuery (graph (bank f))) = some answer := by
  rw [raw_image_replay width]
  exact solve_source_decides_of_common common

theorem solve_cnf_poly : ComputableInPolyTime solveCNF encCNF (encOption encBool) := by
  let graphEnc := encPair (encList encNat) (encList (encPair encNat encNat))
  let read := read_colour_graph_poly.comp parity_source_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph g) read
    (const (encOut := encOption encBool) none) (solve_graph_poly.comp (snd encCNF graphEnc))).of_enc_eq
    (fun f => by cases h : readColourGraph (paritySource f) <;> simp [solveCNF,h])

theorem raw_controls_decide :
    solveCNF (rawColourQuery (graph (bank positiveSample))) = some true ∧
      solveCNF (rawColourQuery (graph (bank negativeSample))) = some false := by
  rw [raw_image_replay ((EUThreeSAT.syntaxCheck_iff positiveSample).mp (by decide)),
    raw_image_replay ((EUThreeSAT.syntaxCheck_iff negativeSample).mp (by decide))]
  decide +kernel

#print axioms canonical_incident
#print axioms canonical_loopless
#print axioms solve_cnf_exact
#print axioms raw_image_replay
#print axioms raw_decides_of_common
#print axioms solve_cnf_poly
#print axioms raw_controls_decide

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
