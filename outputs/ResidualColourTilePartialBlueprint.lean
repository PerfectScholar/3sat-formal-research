import ResidualColourAnchoredRefinement
import ResidualColourTileBlueprint

namespace CanonicalResidual.ColourApexFold.TilePartialBlueprint

open TwoPortProjection (Phase interior interior_member)
open LargeGirthPadding (fragment)

def privateNames : List Nat := (List.range 21).map (·+1)

theorem mem_privateNames {v : Nat} : v ∈ privateNames ↔ 0 < v ∧ v < 22 := by
  constructor
  · intro inRange
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inRange
    have bound := List.mem_range.mp hi
    omega
  · rintro ⟨pos,endBefore⟩
    exact List.mem_map.mpr ⟨v-1,List.mem_range.mpr (by omega),by omega⟩

def retained (omitted : List Nat) : List Nat :=
  privateNames.filter fun v => !omitted.contains v

def graph (omitted : List Nat) : Graph := interior fragment (0,22) (retained omitted)

theorem mem_retained {omitted : List Nat} {v : Nat} :
    v ∈ retained omitted ↔ (0 < v ∧ v < 22) ∧ v ∉ omitted := by
  simp only [retained,List.mem_filter,mem_privateNames,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right (fun _ => not_congr (show omitted.contains v = true ↔ v ∈ omitted from List.contains_iff_mem))

theorem graph_nodup (omitted : List Nat) : (graph omitted).1.Nodup := by
  have privateUnique : privateNames.Nodup := List.nodup_range.map
    (fun _ _ eq => Nat.add_right_cancel eq)
  change (0::22::retained omitted).Nodup
  rw [List.nodup_cons,List.nodup_cons]
  exact ⟨fun hit => (List.mem_cons.mp hit).elim (by decide)
    (fun yes => (Nat.lt_irrefl 0 (mem_retained.mp yes).1.1)),
    fun yes => Nat.lt_irrefl 22 (mem_retained.mp yes).1.2,privateUnique.filter _⟩

theorem first (omitted : List Nat) : 0 ∈ (graph omitted).1 := interior_member.mpr (.inl rfl)

theorem last (omitted : List Nat) : 22 ∈ (graph omitted).1 := interior_member.mpr (.inr (.inl rfl))

theorem both_phases {omitted : List Nat} {v : Nat} (pos : 0 < v) (small : v < 22)
    (missing : v ∈ omitted) (same : Bool) : Phase fragment (0,22) (retained omitted) same := by
  cases same
  · exact LargeGirthTilePhases.different_for_every_trace _
  · exact LargeGirthTilePhases.same_if_missing pos small (fun yes => (mem_retained.mp yes).2 missing)

def cutsFor (a : Nat) : List Edge := (privateNames.filter (a < ·)).map (a,·)

def doubleCuts : List Edge := privateNames.flatMap cutsFor

theorem mem_doubleCuts {p : Edge} : p ∈ doubleCuts ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 22 := by
  constructor
  · intro atSite
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp atSite
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp rest
    have ⟨inside,ascending⟩ := List.mem_filter.mp hb
    exact ⟨(mem_privateNames.mp ha).1,of_decide_eq_true ascending,(mem_privateNames.mp inside).2⟩
  · rintro ⟨pos,ascending,small⟩
    exact List.mem_flatMap.mpr ⟨p.1,mem_privateNames.mpr ⟨pos,ascending.trans small⟩,
      List.mem_map.mpr ⟨p.2,List.mem_filter.mpr ⟨mem_privateNames.mpr ⟨pos.trans ascending,small⟩,
        decide_eq_true ascending⟩,by cases p; rfl⟩⟩

def missingPair (p : Edge) : List Nat := [p.1,p.2]

def double (p : Edge) : Graph := graph (missingPair p)

def rounds : Nat := 4

def badges (p : Edge) : AnchoredRefinement.Ranks := AnchoredRefinement.refine (double p) (0,22) rounds

theorem double_count : doubleCuts.length = 210 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem pair_1_10_separates : AnchoredRefinement.separates (badges (1,10)) = true := by decide +kernel

end CanonicalResidual.ColourApexFold.TilePartialBlueprint
