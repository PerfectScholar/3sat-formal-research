import ResidualBorrowedCoverNeighborhoodCut
import Mathlib.Data.Nat.Pairing

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.PaletteWidth

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000

abbrev Cell (m n : Nat) := Fin m × Fin n

def tag {m n : Nat} (p : Cell m n) : Nat := Nat.pair p.1.val p.2.val

theorem tag_inj (m n : Nat) : Function.Injective (tag (m := m) (n := n)) := by
  intro a b eq
  obtain ⟨rows, colors⟩ := Nat.pair_eq_pair.mp eq
  exact Prod.ext (Fin.ext rows) (Fin.ext colors)

private theorem row_inj : Function.Injective rowKey := by
  intro a b eq
  simpa [rowKey] using eq

def left (m : Nat) : List Clause' :=
  (List.finRange m).map fun i => rowKey i.val

def privateJob {m n : Nat} (p : Cell m n) : Job :=
  (tag p, rowKey p.1.val, rowKey (tag p))

def quotaJob {m n : Nat} (p : Cell m n) : Job :=
  (tag p, rowKey p.1.val, rowKey p.2.val)

def cells (m n : Nat) : List (Cell m n) :=
  (List.finRange m).flatMap fun r => (List.finRange n).map fun c => (r,c)

theorem cell_mem {m n : Nat} (p : Cell m n) : p ∈ cells m n := by
  exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

def privateBoard (m n : Nat) : List Job := (cells m n).map privateJob

def quotaBoard (m n : Nat) : List Job := (cells m n).map quotaJob

def table (m n : Nat) : Rows :=
  (List.finRange n).flatMap fun c =>
    (List.finRange m).flatMap fun r =>
      ((List.finRange m).filter fun s => r != s).map fun s =>
        [(tag (r,c),false),(tag (s,c),false)]

private theorem listed_pair {m n : Nat} {a b : Cell m n} :
    [(tag a,false),(tag b,false)] ∈ table m n ↔ a.1 ≠ b.1 ∧ a.2 = b.2 := by
  constructor
  · intro listed
    obtain ⟨c,_,atColor⟩ := List.mem_flatMap.mp listed
    obtain ⟨r,_,atRow⟩ := List.mem_flatMap.mp atColor
    obtain ⟨s,hs,same⟩ := List.mem_map.mp atRow
    have tags : tag (r,c) = tag a ∧ tag (s,c) = tag b := by simpa using same
    have one := tag_inj m n tags.1
    have two := tag_inj m n tags.2
    have firstRow := congrArg (fun p : Cell m n => p.1) one
    have secondRow := congrArg (fun p : Cell m n => p.1) two
    have firstColor := congrArg (fun p : Cell m n => p.2) one
    have secondColor := congrArg (fun p : Cell m n => p.2) two
    have apart : r ≠ s := bne_iff_ne.mp (List.mem_filter.mp hs).2
    exact ⟨fun eq => apart (firstRow.trans (eq.trans secondRow.symm)),firstColor.symm.trans secondColor⟩
  · rintro ⟨apart,same⟩
    refine List.mem_flatMap.mpr ⟨a.2,List.mem_finRange _,?_⟩
    refine List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,?_⟩
    exact List.mem_map.mpr ⟨b.1,List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr apart⟩,
      by
        have first : (a.1,a.2) = a := rfl
        have second : (b.1,a.2) = b := Prod.ext rfl same
        rw [first,second]⟩

theorem palette_clash {m n : Nat} {a b : Cell m n} :
    clash (table m n) (tag a) (tag b) = true ↔ a.1 ≠ b.1 ∧ a.2 = b.2 := by
  simp only [clash,Bool.or_eq_true,List.contains_iff_mem,listed_pair]
  exact ⟨fun h => h.elim id (fun rev => ⟨rev.1.symm,rev.2.symm⟩),Or.inl⟩

theorem palette_disagrees {m n : Nat} {a b : Cell m n} :
    disagrees (table m n) (privateJob a) (privateJob b) = true ↔ a.1 ≠ b.1 ∧ a.2 = b.2 := by
  constructor
  · intro bad
    exact palette_clash.mp (Bool.and_eq_true_iff.mp bad).2
  · rintro ⟨apart,same⟩
    have names : tag a ≠ tag b := fun eq => apart (congrArg Prod.fst (tag_inj m n eq))
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr fun eq => apart (Fin.ext (row_inj eq)),bne_iff_ne.mpr fun eq => names (row_inj eq)⟩,
      palette_clash.mpr ⟨apart,same⟩⟩

private theorem left_nodup (m : Nat) : (left m).Nodup :=
  (List.nodup_finRange m).map (row_inj.comp Fin.val_injective)

theorem left_length (m : Nat) : (left m).length = m := by
  simp [left]

private theorem board_scope {m n : Nat} {make : Cell m n → Job}
    (key : ∀ p, leftKey (make p) = rowKey p.1.val) :
    InScope (left m) ((cells m n).map make) := by
  intro j hj
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hj
  exact List.mem_map.mpr ⟨p.1,List.mem_finRange _,(key p).symm⟩

theorem private_scope (m n : Nat) : InScope (left m) (privateBoard m n) :=
  board_scope (fun _ => rfl)

theorem quota_scope (m n : Nat) : InScope (left m) (quotaBoard m n) :=
  board_scope (fun _ => rfl)

def selected {m n : Nat} (pick : Fin m → Fin n) : List Job :=
  (List.finRange m).map fun r => privateJob (r,pick r)

theorem selected_full {m n : Nat} (pick : Fin m → Fin n) :
    Full (left m) (privateBoard m n) (selected pick) := by
  refine ⟨?_,?_,?_,by simp [selected,left]⟩
  · intro j hj
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hj
    exact List.mem_map_of_mem (cell_mem (r,pick r))
  · simpa [selected,List.map_map,Function.comp_def,privateJob,leftKey,left] using left_nodup m
  · simp only [selected,List.map_map,Function.comp_def]
    exact (List.nodup_finRange _).map (fun r s eq =>
      congrArg Prod.fst (tag_inj m n (row_inj eq)))

theorem row_choice {m n : Nat} {xs : List Job} (full : Full (left m) (privateBoard m n) xs)
    (r : Fin m) : ∃ c : Fin n, privateJob (r,c) ∈ xs := by
  obtain ⟨j,used,key⟩ := full_uses_row (left_nodup m) (private_scope m n) full
    (k := rowKey r.val) (List.mem_map_of_mem (f := fun x : Fin m => rowKey x.val) (List.mem_finRange r))
  obtain ⟨p,_,same⟩ := List.mem_map.mp (full.available used)
  have eq : p.1 = r := Fin.ext (row_inj ((congrArg leftKey same).trans key))
  exact ⟨p.2, (Prod.ext eq rfl : p = (r,p.2)) ▸ (same.symm ▸ used)⟩

private theorem quota_row_choice {m n : Nat} {xs : List Job}
    (full : Full (left m) (quotaBoard m n) xs) (r : Fin m) : ∃ c : Fin n, quotaJob (r,c) ∈ xs := by
  obtain ⟨j,used,key⟩ := full_uses_row (left_nodup m) (quota_scope m n) full
    (k := rowKey r.val) (List.mem_map_of_mem (f := fun x : Fin m => rowKey x.val) (List.mem_finRange r))
  obtain ⟨p,_,same⟩ := List.mem_map.mp (full.available used)
  have eq : p.1 = r := Fin.ext (row_inj ((congrArg leftKey same).trans key))
  exact ⟨p.2, (Prod.ext eq rfl : p = (r,p.2)) ▸ (same.symm ▸ used)⟩

theorem quota_matching_iff (m n : Nat) :
    reaches m (quotaBoard m n) = true ↔ m ≤ n := by
  have full := reaches_exact (quota_scope m n)
  rw [left_length] at full
  rw [full]
  constructor
  · rintro ⟨xs,full⟩
    choose pick used using quota_row_choice full
    have inj : Function.Injective pick := by
      intro r s eq
      have iso := List.inj_on_of_nodup_map full.rightUnique (used r) (used s)
        (congrArg (fun c : Fin n => rowKey c.val) eq)
      exact congrArg Prod.fst (tag_inj m n (congrArg Prod.fst iso))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick inj
  · intro enough
    let pick : Fin m → Fin n := Fin.castLE enough
    let xs := (List.finRange m).map fun r => quotaJob (r,pick r)
    refine ⟨xs, ⟨?_,?_,?_,by simp [xs,left]⟩⟩
    · intro j hj
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hj
      exact List.mem_map_of_mem (cell_mem (r,pick r))
    · simpa [xs,List.map_map,Function.comp_def,quotaJob,leftKey,left] using left_nodup m
    · simp only [xs,List.map_map,Function.comp_def]
      exact (List.nodup_finRange _).map (fun r s eq => Fin.ext (row_inj eq))

theorem safe_matching_iff (m n : Nat) :
    (∃ xs, Full (left m) (privateBoard m n) xs ∧ Safe (table m n) xs) ↔ m ≤ n := by
  constructor
  · rintro ⟨xs,full,safe⟩
    choose pick used using row_choice full
    have injective : Function.Injective pick := by
      intro r s eq
      by_contra apart
      have ne : leftKey (privateJob (r,pick r)) ≠ leftKey (privateJob (s,pick s)) :=
        fun same => apart (Fin.ext (row_inj same))
      exact Bool.false_ne_true ((safe _ (used r) _ (used s) ne).symm.trans
        (palette_clash.mpr ⟨apart,eq⟩))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick injective
  · intro enough
    let pick : Fin m → Fin n := Fin.castLE enough
    refine ⟨selected pick,selected_full pick,?_⟩
    intro a ha b hb apart
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
    apply Bool.eq_false_of_not_eq_true
    intro hit
    have eq : r = s := Fin.ext (congrArg (fun c : Fin n => c.val) (palette_clash.mp hit).2)
    exact apart (congrArg (fun i : Fin m => rowKey i.val) eq)

#print axioms palette_disagrees
#print axioms selected_full
#print axioms quota_matching_iff
#print axioms safe_matching_iff

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.PaletteWidth
