import ResidualPositiveWitnessLayout
import ResidualPositiveWitnessTriangleProjection

/-! The terminal width bound also holds on any counted relabeling of the prepared image. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness

open Cslib.Logic.PL
open Padding (Gadget)
open LinearEncoding (original)
open TwoTerminal.SignedIncidence.PositiveWitness.Layout (Relation targets_image projected_row_origin)

local notation "marked" => TwoTerminal.SignedIncidence.PositiveWitness.targets
local notation "projectMarked" => TwoTerminal.SignedIncidence.PositiveWitness.project
local notation "retagLit" => TwoTerminal.SignedIncidence.PositiveWitness.Layout.rename

set_option maxHeartbeats 1000000
attribute [local irreducible] prepared

theorem presented_live_witnesses {g : Gadget} {cap : Nat} {f raw : CNF Nat} {name : Nat → Nat}
    (fits : g.formula.numVars ≤ cap) (inj : Function.Injective name)
    (layout : Relation name (prepared g cap f) raw) {v : Nat} :
    v ∈ marked raw ↔ ∃ s ∈ sites f,name (copy s) = v ∧ copy s ∈ (prepared g cap f).vars := by
  rw [targets_image inj layout]
  constructor
  · rintro ⟨w,chosen,equal⟩
    obtain ⟨s,hs,rfl,live⟩ := (live_copies_exact fits).mp chosen
    exact ⟨s,hs,equal,live⟩
  · rintro ⟨s,hs,equal,live⟩
    exact ⟨copy s,(live_copies_exact fits).mpr ⟨s,hs,rfl,live⟩,equal⟩

theorem presented_projection_rows {g : Gadget} {cap : Nat} {f raw : CNF Nat} {name : Nat → Nat}
    (fits : g.formula.numVars ≤ cap) (three : ∀ r ∈ f,r.length = 3) (inj : Function.Injective name)
    (layout : Relation name (prepared g cap f) raw) {q : Clause Nat} (found : q ∈ projectMarked raw) :
    q = [] ∨ ∃ s ∈ f,q ⊆ s.relabel (name ∘ original) := by
  obtain ⟨r,hr,same⟩ := projected_row_origin inj layout found
  have present (k : Literal Nat) (used : k ∈ q) : ∃ l ∈ r,retagLit name l = k := by
    have hit := List.mem_toFinset.mpr used
    rw [← same,List.mem_toFinset] at hit
    exact List.mem_map.mp hit
  rcases collapsed_row_source fits three (show r ∈ collapsed g cap f from hr) with rfl | ⟨s,hs,_,sub⟩
  · exact .inl (List.eq_nil_iff_forall_not_mem.mpr (fun l used =>
      let ⟨k,h,_⟩ := present l used
      List.not_mem_nil h))
  · refine .inr ⟨s,hs,fun k used => ?_⟩
    obtain ⟨l,hl,rfl⟩ := present k used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (sub hl)
    exact List.mem_map.mpr ⟨t,ht,rfl⟩

theorem presented_projection_width {g : Gadget} {cap : Nat} {f raw : CNF Nat} {name : Nat → Nat}
    (fits : g.formula.numVars ≤ cap) (three : ∀ r ∈ f,r.length = 3) (inj : Function.Injective name)
    (layout : Relation name (prepared g cap f) raw) {q : Clause Nat} (found : q ∈ projectMarked raw) :
    q.dedup.length ≤ 3 := by
  rcases presented_projection_rows fits three inj layout found with rfl | ⟨s,hs,sub⟩
  · simp
  · have included : q.dedup ⊆ s.relabel (name ∘ original) :=
      fun _ hit => sub (List.mem_dedup.mp hit)
    have width : (s.relabel (name ∘ original)).length = 3 := by
      simpa only [Clause.relabel,List.length_map] using three s hs
    exact ((List.nodup_dedup _).length_le_of_subset included).trans width.le

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness

namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout

open Cslib.Logic.PL

private def witness : CNF Nat := [[(0,true),(1,true)],[(0,false),(3,false)],[(1,false),(4,false)]]

private def reversed : CNF Nat := (witness.map (fun r => (r.map (rename (· + 8))).reverse)).reverse

theorem reorder_preserves_projection :
    Relation (· + 8) witness reversed ∧
      targets witness = [0,1] ∧ targets reversed = [9,8] ∧
      ∀ r ∈ project reversed,r.toFinset = ([(11,false),(12,false)] : Clause Nat).toFinset := by
  refine ⟨?_,by decide,by decide,?_⟩
  · unfold Relation reversed
    rw [List.map_reverse,List.map_map]
    refine (List.Perm.of_eq ?_).trans (List.reverse_perm _).symm
    apply List.map_congr_left
    intro row _
    ext l
    simp
  · have output : project reversed = [[(11,false),(12,false)]] ∨ project reversed = [[(12,false),(11,false)]] :=
      by decide +kernel
    intro r present
    rcases output with h | h <;> rw [h] at present <;>
      obtain rfl := List.mem_singleton.mp present <;> decide

theorem repeating_an_owner_changes_selection :
    (∀ r : Clause Nat,r ∈ witness ++ [[(0,false),(3,false)]] ↔ r ∈ witness) ∧
      0 ∈ targets witness ∧ 0 ∉ targets (witness ++ [[(0,false),(3,false)]]) := by
  refine ⟨?_,by decide,by decide⟩
  intro r
  exact ⟨fun seen => (List.mem_append.mp seen).elim id
    (fun h => (List.mem_singleton.mp h).symm ▸ (by decide : [(0,false),(3,false)] ∈ witness)),
    fun seen => List.mem_append_left _ seen⟩

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout
