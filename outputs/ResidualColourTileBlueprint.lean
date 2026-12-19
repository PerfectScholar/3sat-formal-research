import ResidualColourTileKeys
import ResidualColourLargeGirthTilePhases

namespace CanonicalResidual.ColourApexFold.TileBlueprint

open TwoPortProjection (Phase interior interior_member)
open LargeGirthPadding (fragment)

def holes : List Nat := List.range 22

def retained (hole : Nat) : List Nat := ((List.range 21).map (·+1)).filter (· != hole)

def graph (hole : Nat) : Graph := interior fragment (0,22) (retained hole)

def tags (hole : Nat) : TileKeys.Keys := TileKeys.keys (graph hole) (0,22)

def catalogue : List (Nat × TileKeys.Keys) := holes.map fun h => (h,tags h)

theorem first_listed (hole : Nat) : 0 ∈ (graph hole).1 := interior_member.mpr (.inl rfl)

theorem last_listed (hole : Nat) : 22 ∈ (graph hole).1 := interior_member.mpr (.inr (.inl rfl))

theorem mem_retained {hole j : Nat} : j ∈ retained hole ↔ 0 < j ∧ j < 22 ∧ j ≠ hole := by
  constructor
  · intro used
    obtain ⟨range,off⟩ := List.mem_filter.mp used
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp range
    have small := List.mem_range.mp hk
    exact ⟨by omega,by omega,bne_iff_ne.mp off⟩
  · rintro ⟨pos,small,off⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by omega⟩,bne_iff_ne.mpr off⟩

theorem graph_nodup (hole : Nat) : (graph hole).1.Nodup := by
  have privateNames : (retained hole).Nodup := ((List.nodup_range).map (fun a b same => Nat.add_right_cancel same)).filter _
  change (0::22::retained hole).Nodup
  rw [List.nodup_cons,List.nodup_cons]
  exact ⟨fun h => (List.mem_cons.mp h).elim (by decide) (fun kept => (Nat.lt_irrefl _ (mem_retained.mp kept).1)),
    fun h => (Nat.lt_irrefl _ (mem_retained.mp h).2.1),privateNames⟩

theorem eq_phase {hole : Nat} (small : hole < 22) :
    (hole != 0) = true ↔ Phase fragment (0,22) (retained hole) true := by
  constructor
  · intro off
    have positive : 0 < hole := Nat.pos_of_ne_zero (bne_iff_ne.mp off)
    exact LargeGirthTilePhases.same_if_missing positive small (fun h => (mem_retained.mp h).2.2 rfl)
  · intro fit
    obtain ⟨j,pos,bound,missing⟩ := LargeGirthTilePhases.same_requires_missing fit
    apply bne_iff_ne.mpr
    rintro rfl
    exact missing (mem_retained.mpr ⟨pos,bound,Nat.ne_of_gt pos⟩)

def uniqueTags (hole : Nat) : Bool :=
  let values := (tags hole).map Prod.snd
  values.dedup.length == values.length

theorem tags_unique {hole : Nat} (small : hole < 22) (checked : holes.all uniqueTags = true) :
    ((tags hole).map Prod.snd).Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp (List.all_eq_true.mp checked hole (List.mem_range.mpr small)))

end CanonicalResidual.ColourApexFold.TileBlueprint
