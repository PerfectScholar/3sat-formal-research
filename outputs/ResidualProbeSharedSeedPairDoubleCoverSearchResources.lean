import ResidualProbeSharedSeedPairDoubleCoverSearchTree

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

inductive Reaches (root : SearchQuery) : SearchQuery → Prop where
  | start : Reaches root root
  | left {q child} : Reaches root q → (advance q).2.1 = some child → Reaches root child
  | head {q child} : Reaches root q → (advance q).2.2 = some child → Reaches root child

theorem reachable_resources {root child : SearchQuery} (reached : Reaches root child) :
    child.1.length ≤ root.1.length ∧ vertices child.1 ⊆ vertices root.1 ∧ child.2 ≤ root.2 := by
  have carry {q child : SearchQuery} {loss : Nat} (bound : ChildBound q child loss)
      (old : q.1.length ≤ root.1.length ∧ vertices q.1 ⊆ vertices root.1 ∧ q.2 ≤ root.2) :
      child.1.length ≤ root.1.length ∧ vertices child.1 ⊆ vertices root.1 ∧ child.2 ≤ root.2 :=
    ⟨bound.edgeCount.trans old.1,fun _ h => old.2.1 (bound.names h),bound.budget.trans old.2.2⟩
  induction reached with
  | start => exact ⟨le_rfl,fun _ h => h,le_rfl⟩
  | left _ h ih => exact carry ((advance_child_bounds _).1 _ h) ih
  | head _ h ih => exact carry ((advance_child_bounds _).2 _ h) ih

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Q := encPair Es N

def inputBitEnvelope (n : Nat) : Nat := 2*(n*(6*n+3))+n+1

theorem reachable_bit_length {root child : SearchQuery} (reached : Reaches root child) :
    (Q child).length ≤ inputBitEnvelope ((Q root).length) := by
  let bits := (Q root).length
  obtain ⟨edges,labels,budget⟩ := reachable_resources reached
  have encRoot : (Es root.1).length ≤ bits := length_le_encPair_left Es N root
  have rowCount := edges.trans ((length_le_length_encList E root.1).trans encRoot)
  have nameBound {x : Nat} (seen : x ∈ vertices child.1) : (N x).length ≤ bits := by
    obtain ⟨e,used,side⟩ := vertices_iff.mp (labels seen)
    have available := (length_le_encList_of_mem E used).trans encRoot
    rcases side with rfl | rfl
    · exact (length_le_encPair_left N N e).trans available
    · exact (length_le_encPair_right N N e).trans available
  have perRow (e : Nat × Nat) (used : e ∈ child.1) : (E e).length ≤ 3*bits+1 := by
    have a := nameBound (vertices_iff.mpr ⟨e,used,.inl rfl⟩)
    have b := nameBound (vertices_iff.mpr ⟨e,used,.inr rfl⟩)
    rw [length_encPair]
    omega
  have rowTape := length_encList_le E child.1 perRow
  have width : 2*(3*bits+1)+1 = 6*bits+3 := by omega
  rw [width] at rowTape
  have rows : (Es child.1).length ≤ bits*(6*bits+3) := rowTape.trans (Nat.mul_le_mul_right (6*bits+3) rowCount)
  have money : (N child.2).length ≤ bits := (length_encNat_mono budget).trans (length_le_encPair_right Es N root)
  rw [length_encPair]
  change 2*(Es child.1).length+1+(N child.2).length ≤ inputBitEnvelope bits
  unfold inputBitEnvelope
  omega

def satGraphQuery (f : CNF Nat) : SearchQuery :=
  let q := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  (Tie.FixedPoint.clean q.graph,q.k)

theorem sat_graph_query_poly : ComputableInPolyTime satGraphQuery encCNF Q := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have k : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  exact ((Tie.FixedPoint.clean_poly.comp graph).prod k).comp
    (IndependentSet.computableInPolyTime_toVertexCover.comp SAT.computableInPolyTime_toIndependentSet)

theorem sat_initial_size_is_poly : PolyBounded (fun f : CNF Nat => (encCNF f).length)
    (fun f => (Q (satGraphQuery f)).length) := sat_graph_query_poly.polyBounded_length

theorem P_eq_NP_of_full_search_poly (time : ComputableInPolyTime solveSAT encCNF encBool)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solveSAT,time,fun f => (solve_sat_exact f).symm⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
