import ResidualSignedChoiceCyclicSupportScan

namespace CanonicalResidual.SignedChoice.CyclicSupport

def exampleNames : List Nat := List.range 7

def disjointArcs : Edges := (exampleNames.map fun v => (v,v)) ++ [(0,1),(1,0),(2,3),(3,4),(4,2)]

def openArcs : Edges := disjointArcs ++ [(0,2),(1,3),(2,5),(3,6),(5,6)]

def openGraph : Graph := (exampleNames,openArcs)

def joinedGraph : Graph := (exampleNames,openArcs ++ [(4,0)])

private theorem closed_of_test (g : Graph)
    (vertices : g.2.all (fun e => g.1.contains e.1 && g.1.contains e.2) = true)
    (loops : g.1.all (fun v => g.2.contains (v,v)) = true) : Closed g := by
  exact ⟨fun e used =>
    let h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp vertices e used)
    ⟨List.contains_iff_mem.mp h.1,List.contains_iff_mem.mp h.2⟩,
    fun v used => List.contains_iff_mem.mp (List.all_eq_true.mp loops v used)⟩

theorem open_closed : Closed openGraph := by
  apply closed_of_test <;> decide +kernel

theorem joined_closed : Closed joinedGraph := by
  apply closed_of_test <;> decide +kernel

theorem one_way_sites_erased : supported openGraph = disjointArcs := by decide +kernel

theorem open_pair : compress openGraph = some [(0,1),(1,0),(2,3),(3,4),(4,2),(5,5),(6,6)] := by
  decide +kernel

theorem return_creates_extra_choice : alternatives (supported joinedGraph) 0 = [1,2] := by
  decide +kernel

theorem joined_no_pair : compress joinedGraph = none := by decide +kernel

theorem joined_forbids_two_match_cover : ¬ AtMostOneOther (arc joinedGraph) := by
  intro h
  have hit := (compress_detects joined_closed).mpr h
  rw [joined_no_pair] at hit
  contradiction

end CanonicalResidual.SignedChoice.CyclicSupport
