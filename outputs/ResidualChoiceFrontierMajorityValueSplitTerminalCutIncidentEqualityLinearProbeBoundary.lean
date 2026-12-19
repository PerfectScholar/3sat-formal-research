import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearProbeNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple)
open Cslib.Logic.PL

def depthTwoRows : Form :=
  [(5,0,4),(7,2,3),(8,2,6),(5,1,2),(3,8,0),(4,6,3),(1,7,8),(6,7,0)]

def depthTwoControl : Form :=
  [(5,0,4),(7,2,3),(8,2,6),(5,1,2),(3,8,0),(4,6,3),(7,1,8),(6,7,0)]

def depthTwoQuery : Query := (depthTwoRows,1,4)

def depthTwoControlQuery : Query := (depthTwoControl,1,4)

theorem depth_two_same_support :
    depthTwoRows.map (fun r => (Names r).toFinset) =
      depthTwoControl.map (fun r => (Names r).toFinset) := by
  decide +kernel

theorem depth_two_linear : Linear depthTwoRows ∧ Linear depthTwoControl := by
  constructor <;> unfold Linear <;> decide +kernel

private def signedCandidates (f : Form) : List ParityReach.Edge :=
  (HornPair.pairs (body f).distinctVars).filter (fun e => !e.2.2 && HornPair.detectsOne (body f) e)

private theorem no_edges_of_filter {f : Form}
    (shape : HornPair.UniqueLits (body f)) (empty : signedCandidates f = []) : equalityEdges f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨u,v⟩ used
  have hit := equalityEdges_exact.mp used
  rw [← HornPair.evidenceOne_eq shape] at hit
  obtain ⟨present,detected⟩ := List.mem_filter.mp hit
  have impossible : (u,v,false) ∈ signedCandidates f :=
    List.mem_filter.mpr ⟨present,Bool.and_eq_true_iff.mpr ⟨rfl,detected⟩⟩
  rw [empty] at impossible
  exact List.not_mem_nil impossible

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem depth_two_no_depth_one_edges :
    equalityEdges depthTwoRows = [] ∧ equalityEdges depthTwoControl = [] := by
  constructor
  · apply no_edges_of_filter
    · unfold HornPair.UniqueLits
      decide +kernel
    · decide +kernel
  · apply no_edges_of_filter
    · unfold HornPair.UniqueLits
      decide +kernel
    · decide +kernel

private theorem depth_two_trace (b : Bool) :
    Probe.Trace 2 (HornPair.badPhase (body depthTwoRows) (1,4,false) b) := by
  apply Probe.Trace.split 0
  all_goals apply Probe.Trace.split 3
  all_goals
    apply (Probe.scan_iff 0 _).mp
    cases b <;> decide +kernel

theorem depth_two_detects_terminal : HornPair.detectsAt 2 (body depthTwoRows) (1,4,false) = true :=
  Bool.and_eq_true_iff.mpr
    ⟨(Probe.scan_iff ..).mpr (depth_two_trace false),(Probe.scan_iff ..).mpr (depth_two_trace true)⟩

theorem depth_two_unsat : ¬ Pinned depthTwoQuery := by
  rintro ⟨a,model,yes,no⟩
  have same := HornPair.detectsAt_sound depth_two_detects_terminal ((body_exact _ _).mpr model)
  change (a 1 ^^ a 4) = false at same
  change a 1 = true at yes
  change a 4 = false at no
  rw [yes,no] at same
  exact Bool.noConfusion same

theorem depth_two_control_sat : Pinned depthTwoControlQuery := by
  let a (n : Nat) : Bool := n == 1
  refine ⟨a,?_,rfl,rfl⟩
  intro row used
  simp only [depthTwoControlQuery,depthTwoControl,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem contract_of_no_edges {q : Query} (empty : equalityEdges q.1 = []) :
    contract q = q := by
  unfold contract
  rw [empty]
  have no : Batch.aliases [] = [] := rfl
  have names : Batch.lookup [] = id := rfl
  have rename : Pivot.rename id = id := by
    funext r
    obtain ⟨x,y,z⟩ := r
    rfl
  rw [no,Batch.renameQuery,names,rename,List.map_id]
  exact Prod.eta q

theorem depth_two_left_unchanged :
    contract depthTwoQuery = depthTwoQuery ∧ contract depthTwoControlQuery = depthTwoControlQuery :=
  ⟨contract_of_no_edges depth_two_no_depth_one_edges.1,contract_of_no_edges depth_two_no_depth_one_edges.2⟩

theorem anchor_declines_seedless {q : Query} (shape : Linear q.1) (pins : q.2.1 ≠ q.2.2)
    (separate : ∀ r ∈ q.1, ¬ (q.2.1 ∈ Names r ∧ q.2.2 ∈ Names r)) {x y z : Nat}
    (used : (x,y,z) ∈ q.1)
    (off : ∀ n ∈ Names (x,y,z), n ≠ q.2.1 ∧ n ≠ q.2.2) :
    Anchors.decide q = none := by
  have empty : Anchors.saturated q = [] := by
    apply Anchors.saturated_empty
    apply Anchors.advance_empty ?_ separate
    rintro ⟨a,b,c⟩ live
    exact (row_distinct shape live).2.2
  have clear (n : Nat) (localName : n ∈ Names (x,y,z)) :
      Anchors.colour (q,[]) n = none := by
    obtain ⟨a,b⟩ := off n localName
    simp [Anchors.colour,Anchors.empty_connected,a.symm,b.symm]
  have xClear := clear x (by simp [Names,Pivot.rowNames])
  have yClear := clear y (by simp [Names,Pivot.rowNames])
  have zClear := clear z (by simp [Names,Pivot.rowNames])
  obtain ⟨xy,xz,_⟩ := row_distinct shape used
  have kept : Anchors.rowResidual (q,[]) (x,y,z) = Anchors.rowCNF (x,y,z) := by
    have notImplied : Anchors.implied (q,[]) (x,y,z) = false := by
      simp [Anchors.implied,Bool.eq_false_iff,Anchors.empty_connected,xy,xz]
    rw [Anchors.rowResidual,ite_eq_right (by simp [notImplied])]
    simp [Anchors.rowCNF,Anchors.clauseResidual,xClear,yClear,zClear]
  have wide : Anchors.narrow (Anchors.compile (q,[])) = false := by
    let c : Clause Nat := [(x,false),(y,true),(z,true)]
    have live : c ∈ Anchors.rowResidual (q,[]) (x,y,z) := by
      rw [kept]
      exact List.mem_cons_self
    have member : c ∈ Anchors.compile (q,[]) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x,y,z),used,live⟩)
    exact Bool.eq_false_iff.mpr fun ready =>
      (by decide : ¬ (3 : Nat) ≤ 2) (Anchors.narrow_exact.mp ready c member)
  simp only [Anchors.decide,empty,Anchors.empty_connected,ite_eq_right pins,wide,Bool.false_eq_true,ite_false]

theorem depth_two_pair_declines :
    decide depthTwoQuery = none ∧ decide depthTwoControlQuery = none := by
  unfold decide
  rw [depth_two_left_unchanged.1,depth_two_left_unchanged.2]
  exact ⟨anchor_declines_seedless depth_two_linear.1 (by decide) (by decide +kernel)
      (show (7,2,3) ∈ depthTwoRows by decide) (by decide),
    anchor_declines_seedless depth_two_linear.2 (by decide) (by decide +kernel)
      (show (7,2,3) ∈ depthTwoControl by decide) (by decide)⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
