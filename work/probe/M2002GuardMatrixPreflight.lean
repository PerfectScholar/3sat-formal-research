import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.GuardMatrixPreflight

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

abbrev Edge := Nat × Nat

def negativeRow (e : Edge) : Clause Nat := [(e.1,false),(e.2,false)]

def positive (v : Nat) : Literal Nat := (v,true)

theorem mutex_feasible (edges : List Edge) (ps : List Nat) :
    Shared.check (GuardImplicationTable.build (edges.map negativeRow)) (ps.map positive) = true ↔
      ∀ e ∈ edges, ¬(e.1 ∈ ps ∧ e.2 ∈ ps) := by
  let f : CNF Nat := edges.map negativeRow
  have width : Binary f := by
    intro r used
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
    exact le_rfl
  rw [Shared.pairwise_extend width,viable_exact width]
  constructor
  · rintro ⟨a,body,pins⟩ e used ⟨left,right⟩
    have x := pins (positive e.1) (List.mem_map_of_mem left)
    have y := pins (positive e.2) (List.mem_map_of_mem right)
    have row := (CNF.eval_eq_true_iff ..).mp body _ (List.mem_map_of_mem used)
    change a e.1 = true at x
    change a e.2 = true at y
    simp [negativeRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y] at row
  · intro excludes
    let a (v : Nat) := ps.contains v
    refine ⟨a, (CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c used
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
      have clean := excludes e he
      by_cases left : e.1 ∈ ps
      · have right : e.2 ∉ ps := fun h => clean ⟨left,h⟩
        simp [negativeRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,a,left,right]
      · simp [negativeRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,a,left]
    · intro l used
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact List.contains_iff_mem.mpr hv

def leftHost (i : Nat) : Nat := 8*i + 8
def peerDrop (j : Nat) : Nat := 8*j + 10
def peerBadOutput (j : Nat) : Nat := 8*j + 11
def rightHost (j : Nat) : Nat := 8*j + 13

def probes (i j : Nat) : List Nat := [3,0,peerDrop j,leftHost i,rightHost j]

/-- The first two edge families are local-output guards. The last family
encodes which pairs of old witnesses can share a model. -/
def edges (allow : Nat → Nat → Bool) (m n : Nat) : List Edge :=
  (List.range n).flatMap fun j =>
    [(1,peerBadOutput j),(rightHost j,1)] ++
    ((List.range m).map fun i => (leftHost i,peerBadOutput j)) ++
    ((List.range m).filter fun i => !allow i j).map fun i => (leftHost i,rightHost j)

theorem arbitrary_guard_matrix (allow : Nat → Nat → Bool) {m n i j : Nat} (inside : i < m) (atPeer : j < n) :
    Shared.check (GuardImplicationTable.build ((edges allow m n).map negativeRow))
      ((probes i j).map positive) = allow i j := by
  have badOut (k : Nat) : peerBadOutput k ∉ probes i j := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerBadOutput,peerDrop,leftHost,rightHost]
    omega
  have one : (1 : Nat) ∉ probes i j := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost]
    omega
  have left (k : Nat) : leftHost k ∈ probes i j ↔ k = i := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost]
    omega
  have right (k : Nat) : rightHost k ∈ probes i j ↔ k = j := by
    simp only [probes,List.mem_cons,List.not_mem_nil,or_false,peerDrop,leftHost,rightHost]
    omega
  apply Bool.eq_iff_iff.mpr
  rw [mutex_feasible]
  constructor
  · intro respects
    apply Bool.eq_true_of_not_eq_false
    intro refused
    have hfilter : i ∈ (List.range m).filter (fun i => !allow i j) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr inside,by simp [refused]⟩
    have present : (leftHost i,rightHost j) ∈ edges allow m n := by
      apply List.mem_flatMap.mpr
      refine ⟨j,List.mem_range.mpr atPeer,?_⟩
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun i => (leftHost i,rightHost j)) hfilter)
    exact respects _ present ⟨(left i).mpr rfl,(right j).mpr rfl⟩
  · intro permits e used ⟨seenL,seenR⟩
    obtain ⟨k,_,inRows⟩ := List.mem_flatMap.mp used
    rcases List.mem_append.mp inRows with early | conflict
    · rcases List.mem_append.mp early with unit | guard
      · rcases List.mem_pair.mp unit with rfl | rfl
        · exact one seenL
        · exact one seenR
      · obtain ⟨h,_,rfl⟩ := List.mem_map.mp guard
        exact badOut k seenR
    · obtain ⟨h,which,rfl⟩ := List.mem_map.mp conflict
      have absent := (List.mem_filter.mp which).2
      rw [(left h).mp seenL,(right k).mp seenR,permits] at absent
      contradiction

#print axioms mutex_feasible
def diagonalGuard (n i j : Nat) : Bool :=
  Shared.check (GuardImplicationTable.build ((edges (fun i j => i == j) n n).map negativeRow))
    ((probes i j).map positive)

theorem narrower_peer_list_can_be_avoided {n : Nat} {peers : List Nat}
    (scope : peers ⊆ List.range n) (few : peers.length < n) :
    ∃ i < n, ∀ j ∈ peers, diagonalGuard n i j = false := by
  have missing : ∃ i ∈ List.range n, i ∉ peers := by
    by_contra no
    have covers : List.range n ⊆ peers := by
      intro i hi
      by_contra out
      exact no ⟨i,hi,out⟩
    have size := (List.nodup_range (n := n)).length_le_of_subset covers
    simp only [List.length_range] at size
    omega
  obtain ⟨i,inside,out⟩ := missing
  refine ⟨i,List.mem_range.mp inside,?_⟩
  intro j used
  unfold diagonalGuard
  rw [arbitrary_guard_matrix (fun i j => i == j) (List.mem_range.mp inside) (List.mem_range.mp (scope used))]
  exact Bool.eq_false_iff.mpr (fun same => out ((beq_iff_eq.mp same).symm ▸ used))

theorem no_recipe_avoids_all_peers {n i : Nat} (inside : i < n) :
    ∃ j < n, diagonalGuard n i j = true := by
  refine ⟨i,inside,?_⟩
  simp [diagonalGuard,arbitrary_guard_matrix (fun i j => i == j) inside inside]

#print axioms arbitrary_guard_matrix
#print axioms narrower_peer_list_can_be_avoided
#print axioms no_recipe_avoids_all_peers

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.GuardMatrixPreflight
