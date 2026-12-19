import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSearch

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier

open SignedSharing (Source)
open Merge (Edges Walk connected connected_exact)

set_option maxHeartbeats 1000000

private theorem empty_walk (x y : Nat) : Walk [] x y ↔ x = y :=
  (connected_exact [] x y).symm.trans (Anchors.empty_connected x y)

private theorem empty_conn (x y : Nat) : connected [] x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Anchors.empty_connected,beq_iff_eq]

private theorem single_conn (a b x y : Nat) :
    connected [(a,b)] x y =
      ((x == y) || ((x == a) && (b == y)) || ((x == b) && (a == y))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [connected_exact,walk_cons,empty_walk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  tauto

private theorem project_empty (live : List Nat) : project live [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨x,y⟩ used
  obtain ⟨_,ordered,path⟩ := project_edge.mp used
  exact (Nat.ne_of_lt ordered) ((empty_walk ..).mp path)

private theorem project_single (live : List Nat) (a b : Nat) :
    project live [(a,b)] =
      (pairs live).filter (fun (x,y) => Decidable.decide (x < y) &&
        ((x == y) || ((x == a) && (b == y)) || ((x == b) && (a == y)))) := by
  unfold project
  apply List.filter_congr
  rintro ⟨x,y⟩ _
  rw [single_conn]

private def shared : Query := ([(4,2,3),(5,2,3)],0,1)
private def split : Query := ([(2,3,4),(5,2,3)],0,1)

theorem frontier_sample_supports :
    shared.1.map (fun r => (Pivot.rowNames r).toFinset) =
      split.1.map (fun r => (Pivot.rowNames r).toFinset) := by decide +kernel

private def c₁ : Clause := ((2,4),(3,4))
private def c₂ : Clause := ((2,3),(2,4))
private def tailRow : Clause := ((2,5),(3,5))
private def pins : Ports.Ends := (0,1)

private theorem pins_empty : separated pins [] = true := by
  simp [separated,pins,empty_conn]

private theorem pins_single : separated pins [(2,3)] = true := by
  simp [separated,pins,single_conn]

attribute [local irreducible] project separated

private theorem shared_snapshot : snapshot shared = (pins,[],[c₁,tailRow]) := rfl
private theorem split_snapshot : snapshot split = (pins,[],[c₂,tailRow]) := rfl

private theorem shared_initial : initial 1 (snapshot shared) = (([0,1],[c₁,tailRow]),some [[]]) := by
  rw [shared_snapshot]
  simp only [initial,project_empty]
  change (([0,1],[c₁,tailRow]),limit 1 ([[]].filter (separated pins))) = _
  simp only [List.filter_cons,pins_empty,List.filter_nil,ite_true]
  rfl

private theorem split_initial (cap : Nat) (h : 1 ≤ cap) :
    initial cap (snapshot split) = (([0,1],[c₂,tailRow]),some [[]]) := by
  rw [split_snapshot]
  simp only [initial,project_empty]
  change (([0,1],[c₂,tailRow]),limit cap ([[]].filter (separated pins))) = _
  simp only [List.filter_cons,pins_empty,List.filter_nil,ite_true]
  have keep : limit cap ([[]] : List Edges) = some [[]] := by simp [limit,h]
  exact congrArg (fun store => (([0,1],[c₂,tailRow]),store)) keep

private theorem shared_first :
    layer pins (boundary pins (seenNext [0,1] c₁) (names [tailRow])) c₁ [[]] = [[]] := by
  have live : boundary pins (seenNext [0,1] c₁) (names [tailRow]) = [0,1,2,3] := by decide +kernel
  rw [live,layer]
  change (([project [0,1,2,3] [(2,4)],project [0,1,2,3] [(3,4)]]).filter (separated pins)).dedup = [[]]
  have left : project [0,1,2,3] [(2,4)] = [] := by rw [project_single]; rfl
  have right : project [0,1,2,3] [(3,4)] = [] := by rw [project_single]; rfl
  rw [left,right]
  simp only [List.filter_cons,pins_empty,List.filter_nil,ite_true]
  rfl

private theorem split_first :
    layer pins (boundary pins (seenNext [0,1] c₂) (names [tailRow])) c₂ [[]] = [[(2,3)],[]] := by
  have live : boundary pins (seenNext [0,1] c₂) (names [tailRow]) = [0,1,3,2] := by decide +kernel
  rw [live,layer]
  change (([project [0,1,3,2] [(2,3)],project [0,1,3,2] [(2,4)]]).filter (separated pins)).dedup = [[(2,3)],[]]
  have left : project [0,1,3,2] [(2,3)] = [(2,3)] := by rw [project_single]; rfl
  have right : project [0,1,3,2] [(2,4)] = [] := by rw [project_single]; rfl
  rw [left,right]
  simp only [List.filter_cons,pins_empty,pins_single,List.filter_nil,ite_true]
  rfl

theorem frontier_sample_layers :
    layer pins (boundary pins (seenNext [0,1] c₁) (names [tailRow])) c₁ [[]] = [[]] ∧
    layer pins (boundary pins (seenNext [0,1] c₂) (names [tailRow])) c₂ [[]] = [[(2,3)],[]] :=
  ⟨shared_first,split_first⟩

private theorem last_layer (past : List Nat) :
    layer pins (boundary pins past (names [])) tailRow [[]] = [[]] := by
  have boundaryPins : boundary pins past (names []) = [0,1] := by
    simp [boundary,names,withPins,pins]
  rw [boundaryPins,layer]
  have left : project [0,1] [(2,5)] = [] := by rw [project_single]; rfl
  have right : project [0,1] [(3,5)] = [] := by rw [project_single]; rfl
  change (([project [0,1] [(2,5)],project [0,1] [(3,5)]]).filter (separated pins)).dedup = [[]]
  rw [left,right]
  simp only [List.filter_cons,pins_empty,List.filter_nil,ite_true]
  rfl

theorem frontier_sample_results : solve 1 shared = some true ∧ solve 1 split = none := by
  constructor
  · have first : tick 1 pins (initial 1 (snapshot shared)) =
        ((seenNext [0,1] c₁,[tailRow]),some [[]]) := by
      rw [shared_initial]
      simp only [tick,Option.bind_some,shared_first]
      rfl
    have second : (tick 1 pins (tick 1 pins (initial 1 (snapshot shared)))).2 = some [[]] := by
      rw [first]
      simp only [tick,Option.bind_some,last_layer]
      rfl
    unfold solve
    change (tick 1 pins (tick 1 pins (initial 1 (snapshot shared)))).2.map _ = _
    rw [second]
    rfl
  · have first : tick 1 pins (initial 1 (snapshot split)) =
        ((seenNext [0,1] c₂,[tailRow]),none) := by
      rw [split_initial 1 (by decide)]
      simp only [tick,Option.bind_some,split_first]
      rfl
    unfold solve
    change (tick 1 pins (tick 1 pins (initial 1 (snapshot split)))).2.map _ = _
    rw [first]
    rfl

theorem split_satisfiable : Pinned split := by
  refine ⟨fun v => v == 0,?_,rfl,rfl⟩
  intro r used
  change r ∈ [(2,3,4),(5,2,3)] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact .inl rfl

theorem split_replay :
    let q : Query := ([(2,3,4),(5,2,3)],0,1)
    let first : Clause := ((2,3),(2,4))
    let last : Clause := ((2,5),(3,5))
    initial 1 (snapshot q) = (([0,1],[first,last]),some [[]]) ∧
      layer (0,1) (boundary (0,1) (seenNext [0,1] first) (names [last])) first [[]] = [[(2,3)],[]] ∧
      ∀ seen, layer (0,1) (boundary (0,1) seen (names [])) last [[]] = [[]] :=
  ⟨split_initial 1 (by decide),split_first,last_layer⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier
