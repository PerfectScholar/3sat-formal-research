import ResidualConditionalHornGroupedAffineQuotientResidualMass
import ResidualConditionalHornGroupedAffineQuotientResidualMassFamily

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass

open Cslib.Logic.PL Cslib.Complexity
open SemanticSupport.SignedSaturation (wideRows)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts)
open PinSummary.ClauseHull.Formula (unitPins)

set_option maxRecDepth 19500
set_option maxHeartbeats 4200000

private theorem gate_in_linked {names : List Nat} {j : Nat} (listed : j ∈ names) : cube j ⊆ linked names :=
  fun _ used => List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,listed,used⟩)

private theorem cube_rows_count (names : List Nat) : (names.flatMap cube).length = 4*names.length := by
  simp [List.length_flatMap,cube,AffineCertificate.rows,List.map_const',Nat.mul_comm]

theorem binary_frame_fails {g : Rows} {j : Nat} (inside : cube j ⊆ g) :
    TwoSAT.solve (frame g) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
  let h : Row := [(wire j 0,!(a (wire j 0))),(wire j 1,!(a (wire j 1)))]
  have offered : h ∈ frame g := List.mem_append_right _ (cube_heads inside _ _)
  have active := (CNF.eval_eq_true_iff ..).mp model h offered
  have off : h.eval a = false := by
    unfold h
    cases u : a (wire j 0) <;> cases v : a (wire j 1) <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v]
  exact Bool.false_ne_true (off.symm.trans active)

private theorem initial_pins_avoid {g : Rows} {i j : Nat} (models : GateModels g j)
    (other : j ≠ i) (s : Fin 3) {p : Lit}
    (used : p ∈ pins (layouts g) (focus i)) : p.1 ≠ wire j s := by
  intro eq
  let w : Fin 3 := s + 1
  have diff : s ≠ w := by
    unfold w
    fin_cases s <;> decide
  have initial := models.allTrue
  have changed := models.toggle diff
  have assignedA := false_head_forces_pins initial (focus_false_true i) p used
  have assignedB := false_head_forces_pins changed (focus_false_toggle (Ne.symm other) s w) p used
  have bitFalse : toggled j s w (wire j s) = false := decide_eq_false (fun h => h.1 rfl)
  rw [eq,bitFalse] at assignedB
  exact Bool.false_ne_true (assignedB.trans assignedA.symm)

private theorem row_in_branch {g : Rows} {i j : Nat} (models : GateModels g j)
    (other : j ≠ i) {r : Row} (piece : r ∈ cube j) (present : r ∈ g) :
    r ∈ branchRows g (focus i) := by
  let ps := pins (layouts g) (focus i)
  have avoids : ∀ l ∈ r,∀ p ∈ ps,p.1 ≠ l.1 := by
    intro l inRow p used
    obtain ⟨s,eq⟩ := cube_name piece inRow
    rw [eq]
    exact initial_pins_avoid models other s used
  have carried := row_avoids_pins present avoids
  exact List.mem_append_left _ (List.mem_append_right (unitPins ps) carried)

attribute [local irreducible] work rewrite evidence branchRows in
theorem surviving_cube_of_models {g : Rows} {i j : Nat} (models : GateModels g j)
    (other : j ≠ i) (inside : cube j ⊆ g) : cube j ⊆ rewritten g (focus i) := by
  intro r piece
  have proper := cube_shape piece
  have wideRow := row_in_branch models other piece (inside piece)
  have free (l : Lit) (used : l ∈ r) :
      FreeAt (work (AffineCertificate.extract g) (branchRows g (focus i))) l.1 := by
    obtain ⟨s,eq⟩ := cube_name piece used
    rw [eq]
    exact surviving_wire_free_of_models models other s
  unfold rewritten summary
  exact free_row_retained wideRow proper.2.1 proper.2.2 free

theorem surviving_cube {names : List Nat} {g : Rows} (within : g ⊆ linked names)
    {i j : Nat} (other : j ≠ i) (inside : cube j ⊆ g) : cube j ⊆ rewritten g (focus i) :=
  surviving_cube_of_models ((linked_models names j).of_subset within) other inside

private theorem survives_after_delete {names : List Nat} {g : Rows} (models : ∀ j ∈ names, GateModels g j)
    (covers : linked names ⊆ g) (distinct : names.Nodup) (i : Nat) :
    (names.erase i).flatMap cube ⊆ wideRows (rewritten g (focus i)) := by
  intro r used
  obtain ⟨j,chosen,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨other,fromSource⟩ := (List.Nodup.mem_erase_iff distinct).mp chosen
  exact List.mem_filter.mpr
    ⟨surviving_cube_of_models (models j fromSource) other (fun _ h => covers (gate_in_linked fromSource h)) inside,
      decide_eq_true (by rw [(cube_shape inside).1]; decide)⟩

theorem individual_mass_lower_of_models {names : List Nat} {g : Rows}
    (models : ∀ j ∈ names, GateModels g j) (covers : linked names ⊆ g)
    (distinct : names.Nodup) {i : Nat} (chosen : i ∈ names) :
    4*(names.length-1) ≤ rank (rewritten g (focus i)) := by
  have nd := cubes_nodup ((List.erase_sublist (a := i)).nodup distinct)
  have le := nd.length_le_of_subset (survives_after_delete models covers distinct i)
  rw [cube_rows_count,List.length_erase_of_mem chosen] at le
  exact le

theorem individual_mass_lower {names : List Nat} {g : Rows}
    (sameRows : g ⊆ linked names) (covers : linked names ⊆ g)
    (distinct : names.Nodup) {i : Nat} (chosen : i ∈ names) :
    4*(names.length-1) ≤ rank (rewritten g (focus i)) :=
  individual_mass_lower_of_models (fun j _ => (linked_models names j).of_subset sameRows)
    covers distinct chosen

theorem chosen_children_distinct_of_models {names : List Nat} {g : Rows}
    (models : ∀ j ∈ names, GateModels g j) (covers : linked names ⊆ g) (nd : names.Nodup)
    (width : WidthThree g) (rankBound : rank g ≤ 4*names.length) :
    (names.map (fun i => rewritten g (focus i))).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply nd.imp_of_mem
  intro i j hi hj different same
  have mustRetain : names.flatMap cube ⊆ wideRows (rewritten g (focus i)) := by
    intro r used
    obtain ⟨k,inNames,piece⟩ := List.mem_flatMap.mp used
    by_cases eq : k = i
    · have apart : k ≠ j := fun bad => different (eq.symm.trans bad)
      have stays := survives_after_delete models covers nd j
        (List.mem_flatMap.mpr ⟨k,(List.mem_erase_of_ne apart).mpr inNames,piece⟩)
      rw [same]
      exact stays
    · exact survives_after_delete models covers nd i
        (List.mem_flatMap.mpr ⟨k,(List.mem_erase_of_ne eq).mpr inNames,piece⟩)
  have lower := (cubes_nodup nd).length_le_of_subset mustRetain
  rw [cube_rows_count] at lower
  have picked : focus i ∈ selected g := cube_heads (fun _ h => covers (gate_in_linked hi h)) _ _
  have less := (child_rank_lt width picked).trans_le rankBound
  exact (Nat.not_le_of_lt less) lower

theorem chosen_children_distinct {names : List Nat} {g : Rows}
    (part : g ∈ parts (linked names)) (covers : linked names ⊆ g) (nd : names.Nodup) :
    (names.map (fun i => rewritten g (focus i))).Nodup :=
  chosen_children_distinct_of_models (fun j _ => (linked_models names j).of_subset (fun _ h => part_row part h))
    covers nd (part_width (linked_width names) part) ((part_rank_le part).trans (linked_rank names).le)

private theorem selected_child_requested {names : List Nat} (enough : 2 ≤ names.length) {g : Rows}
    (models : ∀ j ∈ names, GateModels g j) (covers : linked names ⊆ g) (nd : names.Nodup)
    {i : Nat} (chosen : i ∈ names) : rewritten g (focus i) ∈ requests g := by
  have inGate : cube i ⊆ g := fun _ h => covers (gate_in_linked chosen h)
  have picked : focus i ∈ selected g := cube_heads inGate _ _
  have left : 0 < (names.erase i).length := by rw [List.length_erase_of_mem chosen]; omega
  obtain ⟨j,kept⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp left)
  obtain ⟨_,listed⟩ := (List.Nodup.mem_erase_iff nd).mp kept
  let row : Row := [(wire j 0,true),(wire j 1,true),(wire j 2,true)]
  have piece : row ∈ cube j := by simp [row,cube,AffineCertificate.rows]
  have retained := survives_after_delete models covers nd i (List.mem_flatMap.mpr ⟨j,kept,piece⟩)
  exact requests_of_wide_model picked (binary_frame_fails inGate)
    (models i chosen).allTrue (focus_false_true i)
    (List.mem_filter.mp retained).1 (by change 2 < 3; decide)

def mass (ps : List Rows) : Nat := (ps.map rank).sum

private theorem mass_mono {left right : List Rows}
    (distinct : left.Nodup) (included : left ⊆ right) : mass left ≤ mass right := by
  obtain ⟨middle,perm,sub⟩ := List.subperm_of_subset distinct included
  exact ((perm.map rank).sum_eq.symm.le).trans (List.Sublist.sum_le_sum (sub.map rank) (fun _ _ => Nat.zero_le _))

attribute [local irreducible] rank rewritten focus in
private theorem chosen_mass_lower {names : List Nat} {g : Rows}
    (models : ∀ j ∈ names, GateModels g j) (covers : linked names ⊆ g) (nd : names.Nodup) :
    names.length*(4*(names.length-1)) ≤ mass (names.map (fun i => rewritten g (focus i))) := by
  let count := 4*(names.length-1)
  let childRank (i : Nat) := rank (rewritten g (focus i))
  have lower : ∀ i ∈ names,(fun _ : Nat => count) i ≤ childRank i :=
    fun i hi => individual_mass_lower_of_models (g := g) (i := i) models covers nd hi
  have summed : (names.map (fun _ => count)).sum ≤ (names.map childRank).sum :=
    List.sum_le_sum lower
  have countSum : (names.map (fun _ => count)).sum = names.length*count := by
    simp [List.map_const']
  rw [countSum] at summed
  simpa only [mass,List.map_map,Function.comp_def] using summed

theorem mass_lower_of_models {f : Rows} {names : List Nat} (included : linked names ⊆ f)
    (models : ∀ j ∈ names, GateModels f j) (width : WidthThree f)
    (rankBound : rank f ≤ 4*names.length) (distinct : names.Nodup) (enough : 2 ≤ names.length) :
    names.length*(4*(names.length-1)) ≤ mass (splitRequests f) := by
  have nonempty : names ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨g,part,covers⟩ := component_cover_linked included nonempty
  have localModels : ∀ j ∈ names, GateModels g j :=
    fun j listed => (models j listed).of_subset (fun _ h => part_row part h)
  have independent := chosen_children_distinct_of_models localModels covers distinct
    (part_width width part) ((part_rank_le part).trans rankBound)
  have onAgenda : names.map (fun i => rewritten g (focus i)) ⊆ splitRequests f := by
    intro r used
    obtain ⟨i,chosen,rfl⟩ := List.mem_map.mp used
    exact List.mem_flatMap.mpr ⟨g,part,selected_child_requested enough localModels covers distinct chosen⟩
  exact (chosen_mass_lower localModels covers distinct).trans (mass_mono independent onAgenda)

theorem family_mass_lower {names : List Nat} (distinct : names.Nodup) (enough : 2 ≤ names.length) :
    names.length*(4*(names.length-1)) ≤ mass (splitRequests (linked names)) :=
  mass_lower_of_models (fun _ h => h) (fun j _ => linked_models names j) (linked_width names)
    (linked_rank names).le distinct enough

theorem family_mass_increases {names : List Nat} (distinct : names.Nodup) (enough : 3 ≤ names.length) :
    rank (linked names) < mass (splitRequests (linked names)) := by
  rw [linked_rank]
  have gain : 4 < 4*(names.length-1) := by omega
  have lower := Nat.mul_lt_mul_of_pos_left gain (by omega : 0 < names.length)
  rw [Nat.mul_comm names.length 4] at lower
  exact lower.trans_le (family_mass_lower distinct (by omega))

#print axioms surviving_cube
#print axioms individual_mass_lower
#print axioms chosen_children_distinct
#print axioms family_mass_lower
#print axioms family_mass_increases
#print axioms mass_lower_of_models

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass
