import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairFixedDemandClique
import ResidualUniqueAutarky

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2300000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

abbrev RowInput := Network × (Nat × Nat)
abbrev encRowInput := encPair encNetwork (encPair encNat encNat)

def UnitData (q : Network) : Prop := (∀ d ∈ q.1, d.2 = 1) ∧ ∀ w ∈ q.2, w.2 = 1

def UnitRowThreshold : Set RowInput :=
  {q | UnitData q.1 ∧ ∃ c ≤ q.2.2, AttainsCost q.1 [0] (fun _ => false) q.2.1 c}

def cliqueRowQuery (x : CliqueInstance) : RowInput :=
  (cliqueFrame x.graph,(x.m,budget x.graph x.m))

theorem clique_frame_unit (G : Graph) : UnitData (cliqueFrame G) := by
  constructor
  · intro d hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    rfl
  · intro w hit
    obtain ⟨p,_,used⟩ := List.mem_flatMap.mp hit
    change w ∈ packet (listedEdge G) p at used
    cases gate : listedEdge G p.1 p.2
    · simp [packet,gate] at used
      rcases used with rfl | rfl <;> rfl
    · have eq : w = ((p.1+1,p.2+1),1) := by simpa [packet,gate] using used
      rw [eq]

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev K := encPair N N
private abbrev Ks := encList K
private abbrev F := encGraph
private abbrev Ws := encWires
private abbrev E := encCliqueInstance

private theorem listed_vertices_poly : ComputableInPolyTime listedVertices F Ns :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (encGraph_vertices_polyTime (id' (encIn := F)))

private theorem all_pairs_poly :
    ComputableInPolyTime (fun xs : List Nat => xs.flatMap fun a => xs.map (a, ·)) Ns Ks := by
  let A := encPair Ns N
  let env := fst A N
  let pair := env.snd'.prod (snd A N)
  let row := mapWithInput (f := fun p b => (p.2,b)) (fst Ns N) pair
  exact flatMapWithInput (f := fun xs a => xs.map (a, ·)) id' row

private theorem packet_poly :
    ComputableInPolyTime (fun p : Graph × (Nat × Nat) => packet (listedEdge p.1) p.2)
      (encPair F K) Ws := by
  let g := fst F K
  let key := snd F K
  let wires := encGraph_edges_polyTime g
  let swapped := key.snd'.prod key.fst'
  let edge := bool_and' (bne key.fst' key.snd') (bool_or' (contains wires key) (contains wires swapped))
  let a := binary_add' key.fst' (const 1)
  let b := binary_add' key.snd' (const 1)
  let sink := const (encIn := encPair F K) (encOut := N) 0
  let unit := const (encIn := encPair F K) (encOut := N) 1
  let both := cons' ((a.prod b).prod unit) (const [])
  let outside := cons' ((a.prod sink).prod unit) (cons' ((b.prod sink).prod unit) (const []))
  refine (edge.ite both outside).of_enc_eq (fun p => ?_)
  simp [packet,listedEdge,Bool.decide_and,Bool.decide_or]

private theorem clique_frame_poly : ComputableInPolyTime cliqueFrame F encNetwork := by
  let record := (binary_add' (id' (encIn := N)) (const 1)).prod (const (encOut := N) 1)
  let demand := (map record).comp listed_vertices_poly
  let pairs := all_pairs_poly.comp listed_vertices_poly
  let edges := flatMapWithInput (f := fun (g : Graph) p => packet (listedEdge g) p) pairs packet_poly
  exact demand.prod edges

theorem clique_row_query_poly : ComputableInPolyTime cliqueRowQuery E encRowInput := by
  let g := encCliqueInstance_graph_polyTime (id' (encIn := E))
  let k := encCliqueInstance_m_polyTime (id' (encIn := E))
  let size := (length_list_binary N).comp (listed_vertices_poly.comp g)
  let internal := binary_mul' k (binary_sub' k (const 1))
  let room := binary_mul' (const 2) (binary_sub' (binary_mul' size k) internal)
  exact (clique_frame_poly.comp g).prod (k.prod room)

theorem unit_fixed_demand_hard : NPHard encRowInput UnitRowThreshold :=
  Clique_npHard.trans ⟨cliqueRowQuery,clique_row_query_poly,fun x => by
    change x ∈ Clique ↔ _ ∧ _
    rw [clique_fixed_demand_iff]
    exact (and_iff_right (clique_frame_unit x.graph)).symm⟩

#print axioms clique_frame_unit
#print axioms clique_row_query_poly
#print axioms unit_fixed_demand_hard

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand
