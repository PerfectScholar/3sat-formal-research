import ResidualPhaseChoiceHellyExact
import ResidualPhaseChoiceHellyNative
import ResidualPhaseChoicePairFixture
import ResidualPhaseChoiceLeafTable

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly

open Cslib.Logic.PL
open BinaryAffine (Lit blocked)
open ChoicePair (Domain Choice State options)

theorem start_congr {left right : CNF Nat} {alphabet : List Lit} {rows : CNF Nat}
    (scope : ChoiceLeaf.Within alphabet rows)
    (same : ∀ pins : List Lit, pins.length ≤ 2 → pins ⊆ alphabet → blocked left pins = blocked right pins) :
    ChoicePair.start left rows = ChoicePair.start right rows := by
  have tr : ChoiceLeaf.trim left rows = ChoiceLeaf.trim right rows := List.map_congr_left (fun r hr =>
    List.filter_congr (fun l hl => by
      simp only [ChoiceLeaf.feasible,same [l] (Nat.le_succ 1) (by simpa [List.subset_def] using scope r hr hl)]))
  let ds := (ChoiceLeaf.trim right rows).zipIdx
  have letter (a : Choice) (ha : a ∈ options ds) : a.2 ∈ alphabet := by
    obtain ⟨d,hd,fromRow⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp fromRow
    have seen := List.mem_map_of_mem (f := Prod.fst) hd
    rw [List.zipIdx_map_fst] at seen
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp seen
    rw [← eq] at hl
    exact scope r hr (List.mem_filter.mp hl).1
  unfold ChoicePair.start
  rw [tr]
  change (ds,ChoicePair.initialRelation left (options ds)) = (ds,ChoicePair.initialRelation right (options ds))
  congr 1
  apply List.flatMap_congr
  intro a ha
  congr 1
  apply List.filter_congr
  intro b hb
  simp only [ChoicePath.compatible,same [a.2,b.2] le_rfl (by simp [List.subset_def,letter a ha,letter b hb])]

theorem run_congr {left right : CNF Nat} {alphabet : List Lit} {rows : CNF Nat}
    (scope : ChoiceLeaf.Within alphabet rows)
    (same : ∀ pins : List Lit, pins.length ≤ 2 → pins ⊆ alphabet → blocked left pins = blocked right pins) :
    run left rows = run right rows := by
  rw [run,run,same [] (Nat.zero_le _) (List.nil_subset _),start_congr scope same]

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def row (v : Nat) : Clause Nat := [(3*v,true),(3*v+1,true),(3*v+2,true)]
def tetraRows : CNF Nat := [row 0,row 1,row 2,row 3]

def forbidColors (u v : Nat) (matchColor : Bool) : CNF Nat :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    if (a == b) == matchColor then [] else [[(3*u+a,false),(3*v+b,false)]]

def tetraCore (conflict : Bool) : CNF Nat :=
  forbidColors 0 1 false ++ forbidColors 0 2 false ++ forbidColors 0 3 false ++
    forbidColors 1 2 true ++ forbidColors 1 3 false ++ forbidColors 2 3 conflict

def tetra (conflict : Bool) : CNF Nat := tetraCore conflict ++ tetraRows
def rawState (conflict : Bool) : State := ChoicePair.start (tetraCore conflict) tetraRows
def firstPivot : Domain := (row 0,0)

private def palette : List Lit := (List.range 12).map (·,true)

private theorem scopes : ChoiceLeaf.Within palette tetraRows := by
  have audit : tetraRows.all (fun r => r.all palette.contains) = true := by decide +kernel
  exact fun r hr l hl => List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp audit r hr) l hl)

private theorem split_core (conflict : Bool) : BinaryAffine.binaryCore (tetra conflict) = tetraCore conflict := by
  cases conflict <;> decide +kernel

private theorem split_rows (conflict : Bool) : ChoicePath.remaining (tetra conflict) = tetraRows := by
  cases conflict <;> decide +kernel

private def negative (r : Clause Nat) : Bool :=
  match r with
  | [(_,false),(_,false)] => true
  | _ => false

private theorem negative_spec {r : Clause Nat} (h : negative r = true) :
    ∃ u v : Nat, r = [(u,false),(v,false)] := by
  rcases r with _ | ⟨⟨u,a⟩,_ | ⟨⟨v,b⟩,_ | ⟨l,tail⟩⟩⟩
  · contradiction
  · cases a <;> contradiction
  · cases a <;> cases b <;> first | exact ⟨u,v,rfl⟩ | contradiction
  · cases a <;> cases b <;> contradiction

private theorem agree (conflict : Bool) (pins : List Lit) (_ : pins.length ≤ 2) (covered : pins ⊆ palette) :
    blocked (BinaryAffine.setup (tetra conflict)).2 pins = blocked (tetraCore conflict) pins := by
  have audit : (tetraCore conflict).all negative = true := by cases conflict <;> decide +kernel
  have visible : palette.all (fun l =>
      (BinaryAffine.boundary (tetra conflict)).contains (Unate.flip l)) = true := by cases conflict <;> decide +kernel
  have pos : palette.all Prod.snd = true := by decide +kernel
  change blocked (BinaryAffine.summary (BinaryAffine.binaryCore (tetra conflict))
    (BinaryAffine.boundary (tetra conflict))) pins = _
  rw [split_core]
  exact ChoiceLeaf.negative_pairs_blocked (fun r hr => negative_spec (List.all_eq_true.mp audit r hr))
    (fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp visible l (covered hl)))
    (fun l hl => List.all_eq_true.mp pos l (covered hl))

theorem raw_agrees (conflict : Bool) :
    attempt (tetra conflict) = run (tetraCore conflict) tetraRows ∧
    ChoicePair.attempt (tetra conflict) = ChoicePair.run (tetraCore conflict) tetraRows := by
  change run (BinaryAffine.setup (tetra conflict)).2 (ChoicePath.remaining (tetra conflict)) = _ ∧
    ChoicePair.run (BinaryAffine.setup (tetra conflict)).2 (ChoicePath.remaining (tetra conflict)) = _
  rw [split_rows]
  exact ⟨run_congr scopes (agree conflict),ChoicePair.run_congr scopes (agree conflict)⟩

theorem three_distinct_choices_live :
    (rawState false).1.head? = some firstPivot ∧ firstPivot.1.Nodup ∧ firstPivot.1.length = 3 := by decide +kernel

theorem legacy_stuck (conflict : Bool) : ChoicePair.attempt (tetra conflict) = none := by
  rw [(raw_agrees conflict).2]
  cases conflict <;> decide +kernel

theorem accepts_three_neighbor_pivot (conflict : Bool) : eligible (rawState conflict) firstPivot = true := by
  cases conflict <;> decide +kernel

theorem first_has_three_neighbors (conflict : Bool) :
    (ChoicePair.neighbors (rawState conflict).2 firstPivot
      (ChoicePair.others (rawState conflict).1 firstPivot)).length = 3 := by
  cases conflict <;> decide +kernel

theorem tetra_sat_answer : attempt (tetra false) = some false := by
  rw [(raw_agrees false).1]
  decide +kernel

theorem tetra_unsat_answer : attempt (tetra true) = some true := by
  rw [(raw_agrees true).1]
  decide +kernel

def allDifferentCore : CNF Nat :=
  forbidColors 0 1 false ++ forbidColors 0 2 false ++ forbidColors 0 3 false ++
    forbidColors 1 2 false ++ forbidColors 1 3 false ++ forbidColors 2 3 false

theorem removing_shared_equality_exposes_obstruction :
    let s := ChoicePair.start allDifferentCore tetraRows
    bad s.2 firstPivot (project s firstPivot) = true := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.accepts_three_neighbor_pivot
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.tetra_sat_answer
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.tetra_unsat_answer
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.removing_shared_equality_exposes_obstruction
