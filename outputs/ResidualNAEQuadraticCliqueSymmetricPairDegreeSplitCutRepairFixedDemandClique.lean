import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairFixedDemandPackets
import CslibFrontier.Computability.Complexity.Problems.Clique

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand

open Cslib Cslib.Complexity
open scoped BigOperators

set_option maxHeartbeats 2400000

def listedVertices (G : Graph) : List Nat := G.vertices.dedup

def listedEdge (G : Graph) (a b : Nat) : Bool :=
  decide (a ≠ b ∧ ((a,b) ∈ G.edges ∨ (b,a) ∈ G.edges))

theorem listed_edge_exact (G : Graph) (a b : Nat) :
    listedEdge G a b = true ↔ G.toSimpleGraph.Adj a b := by
  simp [listedEdge,Graph.toSimpleGraph_adj]

def cliqueFrame (G : Graph) : Network := frame (listedVertices G) (listedEdge G)

def picked (G : Graph) (s : Nat → Bool) : Finset Nat :=
  G.vertices.toFinset.filter fun x => s (x+1) = true

private theorem picked_sum (G : Graph) (s : Nat → Bool) :
    mass (cliqueFrame G).1 s = (picked G s).card := by
  simp only [cliqueFrame,frame,mass,List.map_map,Function.comp_def,listedVertices]
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  simp only [List.toFinset_dedup,picked,Finset.card_filter]

private theorem double_list_sum (xs : List Nat) (nd : xs.Nodup) (f : Nat → Nat → Nat) :
    (((xs.flatMap fun a => xs.map (a, ·)).map fun p => f p.1 p.2)).sum =
      ∑ a ∈ xs.toFinset, ∑ b ∈ xs.toFinset, f a b := by
  have term (ys : List Nat) :
      (((ys.flatMap fun a => xs.map (a, ·)).map fun p => f p.1 p.2)).sum =
        (ys.map fun a => (xs.map fun b => f a b).sum).sum := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_map,Function.comp_def,ih]
  rw [term,← List.sum_toFinset _ nd]
  apply Finset.sum_congr rfl
  intro a _
  exact (List.sum_toFinset _ nd).symm

def adjacentPairs (G : Graph) (xs : Finset Nat) : Finset (Nat × Nat) :=
  xs.offDiag.filter fun p => listedEdge G p.1 p.2 = true

theorem picked_arcs_card (G : Graph) (s : Nat → Bool) :
    selectedArcs (listedEdge G) s ((listedVertices G).flatMap fun u => (listedVertices G).map (u, ·)) =
      (adjacentPairs G (picked G s)).card := by
  unfold selectedArcs
  rw [double_list_sum (listedVertices G) (List.nodup_dedup _) (fun u v => bit (listedEdge G u v && s (u+1) && s (v+1))),
    ← Finset.sum_product (f := fun p : Nat × Nat => bit (listedEdge G p.1 p.2 && s (p.1+1) && s (p.2+1)))]
  have same : adjacentPairs G (picked G s) =
      (G.vertices.toFinset ×ˢ G.vertices.toFinset).filter
        (fun p => (listedEdge G p.1 p.2 && s (p.1+1) && s (p.2+1)) = true) := by
    ext p
    simp only [adjacentPairs,Finset.mem_filter,Finset.mem_offDiag,picked,Finset.mem_product,Bool.and_eq_true]
    have noLoop (h : listedEdge G p.1 p.2 = true) : p.1 ≠ p.2 :=
      ((listed_edge_exact G _ _).mp h).ne
    tauto
  simp only [listedVertices,List.toFinset_dedup,same,Finset.card_filter,bit]

private theorem adjacent_pairs_full {G : Graph} {xs : Finset Nat} :
    adjacentPairs G xs = xs.offDiag ↔ G.toSimpleGraph.IsClique xs := by
  constructor
  · intro eq a ha b hb ne
    have hit : (a,b) ∈ adjacentPairs G xs := eq.symm ▸ Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩
    exact (listed_edge_exact G a b).mp (Finset.mem_filter.mp hit).2
  · intro complete
    apply Finset.filter_eq_self.mpr
    intro p hp
    obtain ⟨a,b,ne⟩ := Finset.mem_offDiag.mp hp
    exact (listed_edge_exact G p.1 p.2).mpr (complete a b ne)

private theorem picked_all (G : Graph) (w : Finset Nat) (inside : ∀ v ∈ w, v ∈ G.vertices) :
    ∃ s : Nat → Bool, s 0 = false ∧ picked G s = w := by
  let s (v : Nat) := if v = 0 then false else decide (v-1 ∈ w)
  refine ⟨s,rfl,?_⟩
  ext a
  simp only [picked,Finset.mem_filter,List.mem_toFinset,s,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨inside a h,h⟩⟩

def budget (G : Graph) (k : Nat) : Nat :=
  2*((listedVertices G).length*k-k*(k-1))

theorem clique_fixed_demand_iff (x : CliqueInstance) :
    x ∈ Clique ↔ ∃ c ≤ budget x.graph x.m, AttainsCost (cliqueFrame x.graph) [0] (fun _ => false) x.m c := by
  let q := cliqueFrame x.graph
  have free : freeDemands q [0] = q.1 := by
    apply List.filter_eq_self.mpr
    intro d hd
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
    simp
  have identify (s : Nat → Bool) (pin : s 0 = false) (count : (picked x.graph s).card = x.m) :
      capacity q.2 s ≤ budget x.graph x.m ↔ (x.graph.toSimpleGraph).IsClique (picked x.graph s) := by
    let n := (listedVertices x.graph).length
    let moves := adjacentPairs x.graph (picked x.graph s)
    let all := (picked x.graph s).offDiag
    have edges : all.card = x.m*(x.m-1) := by
      rw [Finset.offDiag_card,count,Nat.mul_sub_left_distrib,Nat.mul_one]
    have subset : moves ⊆ all := Finset.filter_subset _ _
    have lim : x.m ≤ n := by
      have h := Finset.card_filter_le (s := x.graph.vertices.toFinset) (fun v => s (v+1) = true)
      rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)] at h
      have clean : (picked x.graph s).card ≤ n := by
        simpa only [picked,n,listedVertices,List.toFinset_dedup] using h
      exact count ▸ clean
    have room : x.m*(x.m-1) ≤ n*x.m := by
      rw [Nat.mul_comm n x.m]
      exact Nat.mul_le_mul_left _ (by omega)
    have cut := frame_cut_identity (listedVertices x.graph) (listedEdge x.graph) s pin
    change capacity q.2 s + _ = 2*n*mass q.1 s at cut
    rw [picked_arcs_card,picked_sum,count] at cut
    change capacity q.2 s+2*moves.card = 2*n*x.m at cut
    rw [Nat.mul_assoc] at cut
    have bound : budget x.graph x.m = 2*(n*x.m-x.m*(x.m-1)) := rfl
    constructor
    · intro cheap
      rw [bound] at cheap
      have keep : all.card ≤ moves.card := by omega
      exact adjacent_pairs_full.mp (Finset.eq_of_subset_of_card_le subset keep)
    · intro cl
      have exactSize : moves.card = all.card := congrArg Finset.card (adjacent_pairs_full.mpr cl)
      rw [bound]
      omega
  rw [mem_Clique_iff]
  constructor
  · rintro ⟨xs,inside,cl,count⟩
    obtain ⟨s,pin,chosen⟩ := picked_all x.graph xs inside
    have same : (picked x.graph s).card = x.m := chosen ▸ count
    refine ⟨capacity q.2 s,(identify s pin same).mpr (chosen ▸ cl),s,?_,?_,rfl⟩
    · intro v hv
      have : v = 0 := List.mem_singleton.mp hv
      simpa only [this] using pin
    · rw [free,picked_sum,same]
  · rintro ⟨c,cheap,s,face,load,cap⟩
    have pin := face 0 (List.mem_singleton.mpr rfl)
    have same : (picked x.graph s).card = x.m := by rwa [free,picked_sum] at load
    refine ⟨picked x.graph s,fun v hv => ?_,(identify s pin same).mp (cap.symm ▸ cheap),same⟩
    exact List.mem_toFinset.mp (Finset.mem_filter.mp hv).1

#print axioms listed_edge_exact
#print axioms picked_arcs_card
#print axioms clique_fixed_demand_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand
