import ResidualColourPaletteBoundaryEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.Controls

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack compact_attack_exact)
open CrownSideRepair (boundary mem_boundary)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TwoPortProjection.Discovery (component)

def units (flip : Bool) : CNF Nat := [[(7,true)],[(7,!flip)]]

def core (f : CNF Nat) : Input :=
  (compactAttack f,(SAT.paletteVertex 0,SAT.paletteVertex 1,SAT.paletteVertex 2))

theorem units_sat (flip : Bool) : (units flip).Satisfiable ↔ flip = false := by
  cases flip
  · exact ⟨fun _ => rfl,fun _ => ⟨fun _ => true,by decide +kernel⟩⟩
  · constructor
    · rintro ⟨a,ok⟩
      cases h : a 7 <;> simp [units,CNF.eval_cons,Clause.eval,Literal.eval,h] at ok
    · intro eq
      contradiction

attribute [local irreducible] compactAttack in
theorem core_units_sat (flip : Bool) : Colourable (core (units flip)).1 3 ↔ flip = false := by
  change Colourable (compactAttack (units flip)) 3 ↔ flip = false
  exact (compact_attack_exact (units flip)).trans (units_sat flip)

def twoPieces : List (List Nat) :=
  [[SAT.gadgetVertex 0 1 0,SAT.gadgetVertex 0 1 1],[SAT.gadgetVertex 1 1 0,SAT.gadgetVertex 1 1 1]]

private def checkPieces (p : Input) : Bool :=
  (inner p).all (fun x => twoPieces.any (·.contains x)) &&
  twoPieces.all fun r =>
    r.all (inner p).contains &&
    r.all (fun x => r.all (fun y => x == y || adjacent p.1 x y)) &&
    r.all (fun x => (inner p).all (fun y => r.contains y || !adjacent p.1 x y)) &&
    capacity 2 1 p r

set_option maxRecDepth 6000 in
private theorem checked (flip : Bool) :
    graphTriangle (core (units flip)) = true ∧ checkPieces (core (units flip)) = true := by
  cases flip <;> decide +kernel

private theorem same_border {g : Graph} {r s : List Nat} (same : ∀ v, v ∈ r ↔ v ∈ s) :
    boundary g r = boundary g s := by
  unfold boundary
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,List.any_eq_true]
  exact ⟨fun ⟨out,v,hv,adj⟩ => ⟨fun h => out (List.contains_iff_mem.mpr ((same x).mpr
      (List.contains_iff_mem.mp h))),v,(same v).mp hv,adj⟩,
    fun ⟨out,v,hv,adj⟩ => ⟨fun h => out (List.contains_iff_mem.mpr ((same x).mp
      (List.contains_iff_mem.mp h))),v,(same v).mpr hv,adj⟩⟩

private theorem has_layout {p : Input} (pass : checkPieces p = true) :
    ∀ region ∈ pieces p,capacity 2 1 p region = true := by
  simp only [checkPieces,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.contains_iff_mem,and_assoc] at pass
  intro region hr
  obtain ⟨seed,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨r,hr,root⟩ := pass.1 seed hs
  obtain ⟨live,links,closed,small⟩ := pass.2 r hr
  have scope : PairQuotient.ScopedEdges (hidden p) := OnePortPeel.induced_scope _ _
  have same (x : Nat) : x ∈ piece p seed ↔ x ∈ r := by
    constructor
    · intro hx
      have reaches := (piece_member.mp hx).2
      clear hx
      induction reaches with
      | refl => exact root
      | @tail u v path arc ih =>
        have uLive : u ∈ inner p := live u ih
        have vLive : v ∈ inner p := arc.elim (fun edge => (scope _ edge).2) (fun edge => (scope _ edge).1)
        have near := ((induced_adjacent uLive vLive).symm.trans (adjacent_iff.mpr arc) : adjacent p.1 u v = true)
        exact List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp (closed u ih v vLive)).resolve_right (by simp [near]))
    · intro hx
      have hv := live x hx
      rcases Bool.or_eq_true_iff.mp (links seed root x hx) with equal | edge
      · rw [← beq_iff_eq.mp equal]
        exact piece_root hs
      · exact piece_member.mpr ⟨hv,.single (adjacent_iff.mp ((induced_adjacent hs hv).trans edge))⟩
  have unique : (piece p seed).Nodup := by
    rw [piece_eq_component]
    exact (((List.nodup_dedup _).filter _).filter _)
  have length := unique.length_le_of_subset (fun x => (same x).mp)
  have bounds := Bool.and_eq_true_iff.mp small
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (length.trans (of_decide_eq_true bounds.1)),?_⟩
  rw [same_border same]
  exact bounds.2

theorem graph_verdict (flip : Bool) :
    solveGraph 2 1 (core (units flip)).1 = some (!flip) := by
  have tri := triangle_test_exact.mp (checked flip).1
  obtain ⟨b,hit⟩ := solve_graph_total_of_binary_boundary (by decide : 1 ≤ 2) tri (has_layout (checked flip).2)
  have verdict := (solve_graph_exact hit).trans (core_units_sat flip)
  have eq : b = !flip := by cases b <;> cases flip <;> simp_all
  exact eq ▸ hit

def scopeCounts (p : Input) (parts : List (List Nat)) : List (Nat × Nat × Nat) :=
  parts.map fun r =>
    let ns := boundary p.1 r
    (r.length,(ns.filter fun v => (pinned p v).isNone).length,(free p ns).length)

set_option maxHeartbeats 0 in
/-- info: ([(2, 6, 1), (2, 6, 1)], [(2, 5, 1), (2, 5, 1)]) -/
#guard_msgs in
#eval (scopeCounts (core (units false)) twoPieces,scopeCounts (core (units true)) twoPieces)

end CanonicalResidual.ColourApexFold.PaletteBoundary.Controls
