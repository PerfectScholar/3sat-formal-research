import ResidualPhaseChoiceHellyProduct

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Controls

open ChoicePair (Choice Relation)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

open WideRelativeCompletion.PairCompatibility

theorem shape_of_multipartite {d : Data} (label : Choice → Nat)
    (cross : ∀ a ∈ d.2.2, ∀ b ∈ d.2.2, coherent d.2.1 a b = true ↔ a = b ∨ label a ≠ label b) :
    shape d (tagged d) = true := by
  have representative {a : Choice} (ha : a ∈ d.2.2) :
      classOf d a = (d.2.2.find? (fun b => decide (label a = label b))).getD a := by
    unfold classOf
    congr 1
    apply List.find?_congr
    intro b hb
    by_cases eq : a = b
    · subst b
      simp
    by_cases same : label a = label b
    · have no : coherent d.2.1 a b = false :=
        Bool.eq_false_iff.mpr (fun yes => ((cross a ha b hb).mp yes).elim eq (fun diff => diff same))
      simp [same,no]
    · have yes := (cross a ha b hb).mpr (Or.inr same)
      simp [eq,same,yes]
  have sameLabel {a : Choice} (ha : a ∈ d.2.2) : label a = label (classOf d a) := by
    rw [representative ha]
    cases hit : d.2.2.find? (fun b => decide (label a = label b)) with
    | none => rfl
    | some b =>
      have chosen : decide (label a = label b) = true :=
        List.find?_some (p := fun v => decide (label a = label v)) hit
      exact of_decide_eq_true chosen
  have sameClass {a b : Choice} (ha : a ∈ d.2.2) (hb : b ∈ d.2.2) :
      classOf d a = classOf d b ↔ label a = label b := by
    constructor
    · intro same
      rw [sameLabel ha,sameLabel hb,same]
    · intro same
      rw [representative ha,representative hb,same]
      cases hit : d.2.2.find? (fun v => decide (label b = label v)) with
      | none => exact ((List.find?_eq_none.mp hit) b hb (by simp)).elim
      | some _ => rfl
  apply List.all_eq_true.mpr
  rintro ⟨kx,a⟩ hx
  obtain ⟨ha,rfl⟩ := tagged_spec.mp hx
  apply List.all_eq_true.mpr
  rintro ⟨ky,b⟩ hy
  obtain ⟨hb,rfl⟩ := tagged_spec.mp hy
  apply beq_iff_eq.mpr
  have different := not_congr (sameClass ha hb)
  have equivalent : coherent d.2.1 a b = true ↔ (a == b || classOf d a != classOf d b) = true := by
    simpa only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,different] using cross a ha b hb
  exact Bool.eq_iff_iff.mpr equivalent

theorem inspect_total_of_multipartite {d : Data} (label : Choice → Nat)
    (cross : ∀ a ∈ d.2.2, ∀ b ∈ d.2.2, coherent d.2.1 a b = true ↔ a = b ∨ label a ≠ label b)
    (apart : disjoint d (cells (tagged d)) = true) :
    ∃ b, inspect d = some b := by
  simp [inspect,shape_of_multipartite label cross,apart]

private def value (i : Nat) : Lit := (i,true)
private def offer (i : Nat) : Choice := (i,value 0)

private def table (ws : List Lit) (pool : List Choice) (allows : Lit → Choice → Bool) : Relation :=
  ws.flatMap fun w => (pool.filter (allows w)).flatMap fun a => [((0,w),a),(a,(0,w))]

private def edges (pool : List Choice) (p : Choice → Nat) : Relation :=
  pool.flatMap fun a => (pool.filter (fun b => p a != p b)).map (a,·)

private def part (a : Choice) : Nat := (a.1 - 1) / 2
private def side (a : Choice) : Nat := (a.1 - 1) % 2

private def board (ws : List Lit) (allows : Lit → Choice → Bool) : Data :=
  let pool := (List.range' 1 6).map offer
  ((table ws pool allows,(ws,0)),(edges pool part,pool))

private def tupleBoard (missing : Bool) : Data :=
  board ((List.range (if missing then 7 else 8)).map value)
    (fun w a => (w.1 / (2 ^ part a)) % 2 == side a)

theorem the_old_tripartite_fixed_point_is_accepted_by_counting :
    EdgeNeighborhood.inspectWide (MaximalSupports.compress (tupleBoard false)) = none ∧
      inspect (tupleBoard false) = some true := by
  decide +kernel

theorem deleting_one_tuple_exposes_the_missing_combination :
    let d := tupleBoard true
    let cs := cells (tagged d)
    coveredVolume d cs = 7 ∧ volume cs = 8 ∧ inspect d = some false := by
  decide +kernel

private def strips : Data :=
  board [value 0,value 1] (fun w a => part a != 0 || w.1 == side a)

theorem two_disjoint_witnesses_each_cover_four_selections :
    let cs := cells (tagged strips)
    volume (sections strips cs (value 0)) = 4 ∧ volume (sections strips cs (value 1)) = 4 ∧
      coveredVolume strips cs = 8 ∧ inspect strips = some true := by
  decide +kernel

theorem binary_cell_volume (a b : Choice) (n : Nat) : volume (List.replicate n [a,b]) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n _ => simp [volume,List.replicate_succ,pow_succ,Nat.mul_comm]

private def overlap : Data :=
  board ((List.range 4).map value) (fun w a =>
    if w.1 == 0 then part a != 0 || side a == 0
    else if w.1 == 1 then part a != 1 || side a == 0
    else if part a == 2 then side a == w.1 - 2 else side a == 1)

theorem overlapping_count_is_rejected_even_though_the_grid_is_covered :
    coveredVolume overlap (cells (tagged overlap)) = 10 ∧
      volume (cells (tagged overlap)) = 8 ∧ inspect overlap = none ∧ AllCoherent overlap := by
  have counts : coveredVolume overlap (cells (tagged overlap)) = 10 ∧
      volume (cells (tagged overlap)) = 8 ∧ inspect overlap = none := by decide +kernel
  refine ⟨counts.1,counts.2.1,counts.2.2,?_⟩
  have cert : shape overlap (tagged overlap) = true := by decide +kernel
  apply (coherent_iff_grid cert).mpr
  have complete : (grid (cells (tagged overlap))).all (fun s =>
      overlap.1.2.1.any (fun w => s.all (supports overlap.1 w))) = true := by decide +kernel
  intro s hs
  obtain ⟨w,hw,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete s hs)
  exact ⟨w,hw,fun a ha => List.all_eq_true.mp good a ha⟩

private def conditioned : Data :=
  let ws := (List.range 11).map value
  let pool := (List.range' 1 9).map offer
  let allows := fun (w : Lit) (a : Choice) => if a.1 ≤ 3 then w.1 + 1 != a.1
    else if w.1 < 3 then true else ((w.1-3) / (2^((a.1-4)/2)))%2 == (a.1-4)%2
  ((table ws pool allows,(ws,0)),(edges pool (fun a => if a.1 ≤ 3 then a.1 else 4+(a.1-4)/2),pool))

private def anchors : Triple := (offer 1,offer 2,offer 3)
private def witnesses : Witnesses := (value 0,value 1,value 2)

theorem the_product_branch_applies_after_fixing_three_anchors :
    Anchored.linked conditioned.2.1 anchors = true ∧
      privateWitnesses conditioned.1 anchors witnesses = true ∧
      (MaximalSupports.retained (narrow conditioned anchors witnesses)).length = 8 ∧
      resolves conditioned anchors witnesses = true := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Controls
