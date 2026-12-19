import ResidualBorrowedCoverPaletteWidth

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.PaletteWidth

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000

def Valid {m n : Nat} (pins : List (Cell m n)) : Prop :=
  (pins.map Prod.fst).Nodup ∧ (pins.map Prod.snd).Nodup

def CanAvoid {m n : Nat} (pins : List (Cell m n)) : Prop :=
  ∃ xs, Full (left m) (privateBoard m n) xs ∧
    ∀ p ∈ pins, Avoids (table m n) (privateJob p) xs

def CanExtendAndAvoid {m n : Nat} (pins : List (Cell m n)) : Prop :=
  ∃ xs, Full (left m) (privateBoard m n) xs ∧
    ∀ p ∈ pins, privateJob p ∈ xs ∧ Avoids (table m n) (privateJob p) xs

private theorem some_missing_of_length_lt {n : Nat} (xs : List (Fin n)) (small : xs.length < n) :
    ∃ i, i ∉ xs := by
  classical
  by_contra all
  have sub : List.finRange n ⊆ xs := fun i _ => by
    by_contra free
    exact all ⟨i,free⟩
  have le := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange] at le
  omega

private theorem length_at_most {n : Nat} {xs : List (Fin n)} (unique : xs.Nodup) :
    xs.length ≤ n := by
  simpa only [List.length_finRange] using unique.length_le_of_subset
    (fun c _ => List.mem_finRange c)

theorem avoid_with_pins_below_palette {m n : Nat} {pins : List (Cell m n)}
    (good : Valid pins) (small : pins.length < n) : CanExtendAndAvoid pins := by
  classical
  obtain ⟨free, unused⟩ := some_missing_of_length_lt (pins.map Prod.snd) (by simpa using small)
  let pick (r : Fin m) : Fin n :=
    if h : ∃ c, (r,c) ∈ pins then Classical.choose h else free
  have chosenValue {r : Fin m} {c : Fin n} (present : (r,c) ∈ pins) : pick r = c := by
    have hit : ∃ c, (r,c) ∈ pins := ⟨c,present⟩
    have equal := List.inj_on_of_nodup_map good.1 (Classical.choose_spec hit) present rfl
    simpa [pick,hit] using congrArg Prod.snd equal
  refine ⟨selected pick, selected_full pick, ?_⟩
  rintro ⟨r,c⟩ hp
  have same := chosenValue hp
  refine ⟨?_,?_⟩
  · exact same ▸ (List.mem_map_of_mem (f := fun i => privateJob (i,pick i)) (List.mem_finRange r))
  · intro j hj
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hj
    apply Bool.eq_false_of_not_eq_true
    rintro bad
    obtain ⟨apart, clashColor⟩ := palette_disagrees.mp bad
    by_cases has : ∃ d, (s,d) ∈ pins
    · obtain ⟨d,hd⟩ := has
      have color := clashColor.trans (chosenValue hd)
      have cell := List.inj_on_of_nodup_map good.2 hp hd color
      have rows := congrArg (fun p : Cell m n => p.1) cell
      exact apart rows
    · have empty : pick s = free := by simp [pick,has]
      exact unused (List.mem_map.mpr ⟨(r,c),hp,clashColor.trans empty⟩)

theorem no_avoid_at_capacity {m n : Nat} {pins : List (Cell m n)}
    (crowded : n < m) (good : Valid pins) (large : n ≤ pins.length) : ¬ CanAvoid pins := by
  have upper : pins.length ≤ n := by
    simpa only [List.length_map] using length_at_most good.2
  obtain ⟨r,noRow⟩ := some_missing_of_length_lt (pins.map Prod.fst) (by
    simp only [List.length_map]
    omega)
  rintro ⟨xs,full,away⟩
  obtain ⟨c,used⟩ := row_choice full r
  have live : c ∈ pins.map Prod.snd := by
    by_contra missing
    have extra := length_at_most (List.nodup_cons.mpr ⟨missing,good.2⟩)
    simp only [List.length_cons,List.length_map] at extra
    omega
  obtain ⟨p,hp,same⟩ := List.mem_map.mp live
  have apart : p.1 ≠ r := fun eq => noRow (List.mem_map.mpr ⟨p,hp,eq⟩)
  exact Bool.false_ne_true ((away p hp _ used).symm.trans
    (palette_disagrees.mpr ⟨apart,same⟩))

theorem exact_width {m n : Nat} {pins : List (Cell m n)} (crowded : n < m) (good : Valid pins) :
    (CanAvoid pins ↔ pins.length < n) ∧ (CanExtendAndAvoid pins ↔ pins.length < n) := by
  have weaken : CanExtendAndAvoid pins → CanAvoid pins :=
    fun ⟨xs,full,agrees⟩ => ⟨xs,full,fun a ha => (agrees a ha).2⟩
  have lower : CanAvoid pins → pins.length < n := by
    intro yes
    by_contra no
    exact no_avoid_at_capacity crowded good (by omega) yes
  exact ⟨⟨lower,fun h => weaken (avoid_with_pins_below_palette good h)⟩,
    ⟨fun yes => lower (weaken yes),avoid_with_pins_below_palette good⟩⟩

def pinsAtCapacity (m n : Nat) (enough : n ≤ m) : List (Cell m n) :=
  (List.finRange n).map fun c => (Fin.castLE enough c,c)

theorem pins_capacity_valid (m n : Nat) (enough : n ≤ m) :
    Valid (pinsAtCapacity m n enough) := by
  constructor
  · simp only [pinsAtCapacity,List.map_map,Function.comp_def]
    exact (List.nodup_finRange n).map (fun a b eq => Fin.ext (congrArg (fun c : Fin m => c.val) eq))
  · simpa [pinsAtCapacity,List.map_map,Function.comp_def] using List.nodup_finRange n

theorem arbitrary_width_obstruction (k : Nat) :
    (∀ pins : List (Cell (k + 2) (k + 1)), Valid pins → pins.length ≤ k →
      CanExtendAndAvoid pins) ∧
    (∃ pins : List (Cell (k + 2) (k + 1)), Valid pins ∧ pins.length = k + 1 ∧ ¬ CanAvoid pins) ∧
    ¬ (∃ xs, Full (left (k + 2)) (privateBoard (k + 2) (k + 1)) xs ∧
      Safe (table (k + 2) (k + 1)) xs) := by
  refine ⟨fun pins good cap => avoid_with_pins_below_palette good (by omega), ?_, ?_⟩
  · have enough : k + 1 ≤ k + 2 := by omega
    let pins := pinsAtCapacity (k + 2) (k + 1) enough
    have valid := pins_capacity_valid _ _ enough
    have size : pins.length = k + 1 := by simp [pins,pinsAtCapacity]
    exact ⟨pins,valid,size,no_avoid_at_capacity (by omega) valid (by omega)⟩
  · exact fun yes => (by omega : ¬ k + 2 ≤ k + 1) ((safe_matching_iff ..).mp yes)

theorem original_cut_retains_all (m n : Nat) (many : 1 < n) :
    cut (table m n) m (privateBoard m n) = privateBoard m n := by
  let live := privateBoard m n
  let prof := notes (table m n) live
  have keep : ∀ entry ∈ prof, (!(missing m live prof).contains entry.2) = true := by
    intro entry found
    obtain ⟨j,seen,rfl⟩ := List.mem_map.mp found
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp seen
    have one : Valid [p] := by simp [Valid]
    obtain ⟨xs,full,away⟩ := avoid_with_pins_below_palette one many
    have yes := (outside_matching_exact (a := privateJob p) (private_scope m n)).mpr
      ⟨xs,full,(away p (by simp)).2⟩
    rw [left_length] at yes
    change reaches m (outside live (neighbors (table m n) live (privateJob p))) = true at yes
    simp [missing,yes]
  change ((prof.filter fun entry => !(missing m live prof).contains entry.2).map Prod.fst) = live
  rw [List.filter_eq_self.mpr keep]
  simp [prof,notes,List.map_map,Function.comp_def]

#print axioms avoid_with_pins_below_palette
#print axioms no_avoid_at_capacity
#print axioms exact_width
#print axioms arbitrary_width_obstruction
#print axioms original_cut_retains_all

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.PaletteWidth
