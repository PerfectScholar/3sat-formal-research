import ResidualPhaseChoiceHellyMaximalSupports

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.MaximalSupports.Controls

open ChoicePair (Choice Domain State Relation options)
open BinaryAffine (Lit)
open Anchored (Data Triple)

set_option maxHeartbeats 14000000
set_option maxRecDepth 22000

private def primary : Lit := (0,true)
private def spare : Lit := (1,true)
private def chosen (i : Nat) : Choice := (i,primary)
private def pivot : Domain := ((List.range 8).map (·,true),0)
private def exterior : List Domain :=
  (List.range' 1 6).map (fun i => (if i = 4 then [primary,spare] else [primary],i))

/- Closed relation, with one line for each first offer. The equality below
checks the table used by the projected replay before the Boolean scan. -/
private def relation : Relation :=
  [((0,0,true),(0,0,true)),((0,0,true),(0,1,true)),((0,0,true),(0,2,true)),((0,0,true),(0,3,true)),((0,0,true),(0,4,true)),((0,0,true),(0,5,true)),((0,0,true),(0,6,true)),((0,0,true),(0,7,true)),((0,0,true),(2,0,true)),((0,0,true),(3,0,true)),((0,0,true),(4,0,true)),((0,0,true),(4,1,true)),((0,0,true),(5,0,true)),((0,0,true),(6,0,true)),
   ((0,1,true),(0,0,true)),((0,1,true),(0,1,true)),((0,1,true),(0,2,true)),((0,1,true),(0,3,true)),((0,1,true),(0,4,true)),((0,1,true),(0,5,true)),((0,1,true),(0,6,true)),((0,1,true),(0,7,true)),((0,1,true),(1,0,true)),((0,1,true),(3,0,true)),((0,1,true),(4,0,true)),((0,1,true),(4,1,true)),((0,1,true),(5,0,true)),((0,1,true),(6,0,true)),
   ((0,2,true),(0,0,true)),((0,2,true),(0,1,true)),((0,2,true),(0,2,true)),((0,2,true),(0,3,true)),((0,2,true),(0,4,true)),((0,2,true),(0,5,true)),((0,2,true),(0,6,true)),((0,2,true),(0,7,true)),((0,2,true),(1,0,true)),((0,2,true),(2,0,true)),((0,2,true),(4,0,true)),((0,2,true),(4,1,true)),((0,2,true),(5,0,true)),((0,2,true),(6,0,true)),
   ((0,3,true),(0,0,true)),((0,3,true),(0,1,true)),((0,3,true),(0,2,true)),((0,3,true),(0,3,true)),((0,3,true),(0,4,true)),((0,3,true),(0,5,true)),((0,3,true),(0,6,true)),((0,3,true),(0,7,true)),((0,3,true),(1,0,true)),((0,3,true),(2,0,true)),((0,3,true),(3,0,true)),((0,3,true),(4,1,true)),((0,3,true),(5,0,true)),((0,3,true),(6,0,true)),
   ((0,4,true),(0,0,true)),((0,4,true),(0,1,true)),((0,4,true),(0,2,true)),((0,4,true),(0,3,true)),((0,4,true),(0,4,true)),((0,4,true),(0,5,true)),((0,4,true),(0,6,true)),((0,4,true),(0,7,true)),((0,4,true),(1,0,true)),((0,4,true),(2,0,true)),((0,4,true),(3,0,true)),((0,4,true),(4,0,true)),((0,4,true),(4,1,true)),((0,4,true),(6,0,true)),
   ((0,5,true),(0,0,true)),((0,5,true),(0,1,true)),((0,5,true),(0,2,true)),((0,5,true),(0,3,true)),((0,5,true),(0,4,true)),((0,5,true),(0,5,true)),((0,5,true),(0,6,true)),((0,5,true),(0,7,true)),((0,5,true),(1,0,true)),((0,5,true),(2,0,true)),((0,5,true),(3,0,true)),((0,5,true),(4,0,true)),((0,5,true),(4,1,true)),((0,5,true),(5,0,true)),
   ((0,6,true),(0,0,true)),((0,6,true),(0,1,true)),((0,6,true),(0,2,true)),((0,6,true),(0,3,true)),((0,6,true),(0,4,true)),((0,6,true),(0,5,true)),((0,6,true),(0,6,true)),((0,6,true),(0,7,true)),((0,6,true),(1,0,true)),((0,6,true),(2,0,true)),((0,6,true),(3,0,true)),((0,6,true),(4,1,true)),((0,6,true),(5,0,true)),((0,6,true),(6,0,true)),
   ((0,7,true),(0,0,true)),((0,7,true),(0,1,true)),((0,7,true),(0,2,true)),((0,7,true),(0,3,true)),((0,7,true),(0,4,true)),((0,7,true),(0,5,true)),((0,7,true),(0,6,true)),((0,7,true),(0,7,true)),((0,7,true),(1,0,true)),((0,7,true),(2,0,true)),((0,7,true),(3,0,true)),((0,7,true),(4,1,true)),
   ((1,0,true),(0,1,true)),((1,0,true),(0,2,true)),((1,0,true),(0,3,true)),((1,0,true),(0,4,true)),((1,0,true),(0,5,true)),((1,0,true),(0,6,true)),((1,0,true),(0,7,true)),((1,0,true),(1,0,true)),((1,0,true),(2,0,true)),((1,0,true),(3,0,true)),((1,0,true),(4,0,true)),((1,0,true),(4,1,true)),((1,0,true),(5,0,true)),((1,0,true),(6,0,true)),
   ((2,0,true),(0,0,true)),((2,0,true),(0,2,true)),((2,0,true),(0,3,true)),((2,0,true),(0,4,true)),((2,0,true),(0,5,true)),((2,0,true),(0,6,true)),((2,0,true),(0,7,true)),((2,0,true),(1,0,true)),((2,0,true),(2,0,true)),((2,0,true),(3,0,true)),((2,0,true),(4,0,true)),((2,0,true),(4,1,true)),((2,0,true),(5,0,true)),((2,0,true),(6,0,true)),
   ((3,0,true),(0,0,true)),((3,0,true),(0,1,true)),((3,0,true),(0,3,true)),((3,0,true),(0,4,true)),((3,0,true),(0,5,true)),((3,0,true),(0,6,true)),((3,0,true),(0,7,true)),((3,0,true),(1,0,true)),((3,0,true),(2,0,true)),((3,0,true),(3,0,true)),((3,0,true),(4,0,true)),((3,0,true),(4,1,true)),((3,0,true),(5,0,true)),((3,0,true),(6,0,true)),
   ((4,0,true),(0,0,true)),((4,0,true),(0,1,true)),((4,0,true),(0,2,true)),((4,0,true),(0,4,true)),((4,0,true),(0,5,true)),((4,0,true),(1,0,true)),((4,0,true),(2,0,true)),((4,0,true),(3,0,true)),((4,0,true),(4,0,true)),((4,0,true),(4,1,true)),((4,0,true),(6,0,true)),
   ((4,1,true),(0,0,true)),((4,1,true),(0,1,true)),((4,1,true),(0,2,true)),((4,1,true),(0,3,true)),((4,1,true),(0,4,true)),((4,1,true),(0,5,true)),((4,1,true),(0,6,true)),((4,1,true),(0,7,true)),((4,1,true),(1,0,true)),((4,1,true),(2,0,true)),((4,1,true),(3,0,true)),((4,1,true),(4,0,true)),((4,1,true),(4,1,true)),((4,1,true),(5,0,true)),((4,1,true),(6,0,true)),
   ((5,0,true),(0,0,true)),((5,0,true),(0,1,true)),((5,0,true),(0,2,true)),((5,0,true),(0,3,true)),((5,0,true),(0,5,true)),((5,0,true),(0,6,true)),((5,0,true),(1,0,true)),((5,0,true),(2,0,true)),((5,0,true),(3,0,true)),((5,0,true),(4,1,true)),((5,0,true),(5,0,true)),((5,0,true),(6,0,true)),
   ((6,0,true),(0,0,true)),((6,0,true),(0,1,true)),((6,0,true),(0,2,true)),((6,0,true),(0,3,true)),((6,0,true),(0,4,true)),((6,0,true),(0,6,true)),((6,0,true),(1,0,true)),((6,0,true),(2,0,true)),((6,0,true),(3,0,true)),((6,0,true),(4,0,true)),((6,0,true),(4,1,true)),((6,0,true),(5,0,true)),((6,0,true),(6,0,true))]

private def edges (cut : Bool) : Relation :=
  if cut then relation else relation ++ [(chosen 4,chosen 5),(chosen 5,chosen 4)]

private def fixture (cut : Bool) : State := (pivot :: exterior,edges cut)
private def packed (cut : Bool) : Data :=
  ((edges cut,pivot),(edges cut,(List.range' 1 6).map chosen))

private theorem projectedRows : (project (fixture true) pivot).1 = exterior := by rfl

private def lowPivot : Domain := ([(0,true),(1,true),(2,true)],0)

private theorem projectedLinks : (project (fixture true) pivot).2 = edges true := by
  change (edges true).filter (fun e => ChoicePair.joint (edges true) pivot e.1 e.2) = edges true
  have total : (edges true).all (fun e => ChoicePair.joint (edges true) lowPivot e.1 e.2) = true := by decide +kernel
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨w,hw,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp total e he)
  have live : w ∈ pivot.1 := by
    change w ∈ ([(0,true),(1,true),(2,true)] : List Lit) at hw
    change w ∈ ([(0,true),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true),(7,true)] : List Lit)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw ⊢
    tauto
  exact List.any_eq_true.mpr ⟨w,live,good⟩

private theorem packed_exact :
    trim (((fixture true).2,pivot),((project (fixture true) pivot).2,options (project (fixture true) pivot).1)) =
      packed true := by
  rw [projectedRows,projectedLinks]
  rfl

private def core : Triple := (chosen 1,chosen 2,chosen 3)
private def seeds : Witnesses := ((0,true),(1,true),(2,true))

theorem redundant_values_reduce_five_survivors_to_three :
    let n := narrow (packed true) core seeds
    n.1.2.1.length = 5 ∧ signature n (3,true) = signature n (6,true) ∧
      signature n (7,true) = [] ∧ (retained n).length = 3 := by
  decide +kernel

theorem matched_edge_changes_local_lift_after_compression :
    ShortTail.resolves (packed true) core seeds = false ∧
      resolves (packed true) core seeds = true ∧ resolves (packed false) core seeds = false := by
  decide +kernel

private def clearsAt (a : Choice) : Bool :=
  (packed true).2.2.all fun b => (packed true).2.2.all fun c => checkTripleWith resolves (packed true) (a,b,c)

private theorem clears1 : clearsAt (chosen 1) = true := by decide +kernel
private theorem clears2 : clearsAt (chosen 2) = true := by decide +kernel
private theorem clears3 : clearsAt (chosen 3) = true := by decide +kernel
private theorem clears4 : clearsAt (chosen 4) = true := by decide +kernel
private theorem clears5 : clearsAt (chosen 5) = true := by decide +kernel
private theorem clears6 : clearsAt (chosen 6) = true := by decide +kernel

theorem the_wide_pivot_passes_the_complete_check : refined (fixture true) pivot = true := by
  change checkActiveWith resolves
    (trim (((fixture true).2,pivot),((project (fixture true) pivot).2,options (project (fixture true) pivot).1))) = true
  rw [packed_exact]
  change (packed true).2.2.all clearsAt = true
  apply List.all_eq_true.mpr
  intro a ha
  change a ∈ [chosen 1,chosen 2,chosen 3,chosen 4,chosen 5,chosen 6] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact clears1
  · exact clears2
  · exact clears3
  · exact clears4
  · exact clears5
  · exact clears6

theorem the_wide_pivot_is_eliminated_first : advance (fixture true) = project (fixture true) pivot := by
  have anyEmpty : ChoicePair.emptyDomain (fixture true) = false := by decide +kernel
  have good : eligible (fixture true) pivot = true := by simp [eligible,the_wide_pivot_passes_the_complete_check]
  have chosenRow : pick (fixture true) = some pivot := by
    change (pivot :: _).find? (eligible (fixture true)) = some pivot
    simp [good]
  simp [advance,anyEmpty,chosenRow]

theorem the_projected_fixture_is_accepted : finish (project (fixture true) pivot) = some false := by
  have equal : project (fixture true) pivot = (exterior,edges true) := Prod.ext projectedRows projectedLinks
  rw [equal]
  decide +kernel

private def incomparable : Data :=
  let ws : List Lit := [0,1,2,3].map (·,true)
  let fs := (List.range' 1 4).map chosen
  let pairs := ws.flatMap (fun w => (fs.filter (fun a => w.1 + 1 != a.1)).flatMap
    (fun a => [((0,w),a),(a,(0,w))]))
  ((pairs,(ws,0)),(fs.flatMap (fun a => fs.map (a,·)),fs))

theorem four_incomparable_supports_require_four_representatives (other : List Lit)
    (usesOriginal : other ⊆ incomparable.1.2.1)
    (covers : ∀ w ∈ incomparable.1.2.1, ∃ v ∈ other, signature incomparable w ⊆ signature incomparable v) :
    4 ≤ other.length := by
  have count : (retained incomparable).length = 4 := by decide +kernel
  simpa only [count] using retained_minimal incomparable other usesOriginal covers

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.MaximalSupports.Controls
