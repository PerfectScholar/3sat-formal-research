import ResidualChoiceBundleSupport
import ResidualChoiceBundleComponentsNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Support

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Interface (Cell)

private abbrev F := encFamily
private abbrev G := encPair encUnary (encOption encUnary)
private abbrev C := encSum encNat encVertex
private abbrev B := encList C
private abbrev M := encList B
private abbrev A := encPair G M
private abbrev FG := encPair F G
private abbrev FS := encList F

theorem compatible_poly : ComputableInPolyTime (fun p : Bundle × Bundle => compatible p.1 p.2)
    (encPair B B) encBool := by
  exact allWith (test := fun (p : Bundle × Color) => !p.1.contains p.2)
    (bool_not.comp (contains (fst B C) (snd B C))) (snd B B) (fst B B)

theorem supported_poly : ComputableInPolyTime
    (fun p : (Family × Group) × Bundle => supported p.1.1 p.1.2 p.2)
    (encPair FG B) encBool := by
  let input := encPair FG B
  let env := encPair input A
  let p := fst input A
  let a := snd input A
  have same := beq a.fst' p.fst'.snd'
  let ctx := fst env B
  let b := snd env B
  have someDisjoint := anyWithInput
    (test := fun (p : ((Family × Group) × Bundle) × Cell) d => compatible p.1.2 d)
    a.snd' (compatible_poly.comp (ctx.fst'.snd'.prod b))
  exact allWith (test := fun p : (((Family × Group) × Bundle) × Cell) =>
    (p.2.1 == p.1.1.2) || p.2.2.any (compatible p.1.2))
    (bool_or' same someDisjoint) id' (fst FG B).fst'

theorem prune_poly : ComputableInPolyTime prune F F := by
  let input := encPair F A
  let ctx := fst input B
  let b := snd input B
  have live := supported_poly.comp ((ctx.fst'.prod ctx.snd'.fst').prod b)
  have filtered := filterWithInput (test := fun (p : Family × Cell) b => supported p.1 p.2.1 b)
    (snd F A).snd' live
  exact mapWithInput (f := fun (cells : Family) (a : Cell) =>
    (a.1,a.2.filter (supported cells a.1))) id' ((snd F A).fst'.prod filtered)

theorem prune_size (cells : Family) :
    (F (prune cells)).length ≤ (F cells).length ∧
      ((F (prune cells)).length = (F cells).length → prune cells = cells) :=
  Interface.filterMenus_size (fun a => supported cells a.1) cells

theorem step_poly : ComputableInPolyTime step F F := prune_poly.comp Interface.step_poly

theorem step_size (cells : Family) :
    (F (step cells)).length ≤ (F cells).length ∧
      ((F (step cells)).length = (F cells).length → step cells = cells) := by
  have first := Interface.step_size cells
  change (F (Interface.step cells)).length ≤ (F cells).length ∧
    ((F (Interface.step cells)).length = (F cells).length → Interface.step cells = cells) at first
  have thenPrune := prune_size (Interface.step cells)
  refine ⟨thenPrune.1.trans first.1,fun eq => ?_⟩
  change (F (prune (Interface.step cells))).length = (F cells).length at eq
  exact (thenPrune.2 (by omega)).trans (first.2 (by omega))

def normalize (cells : Family) : Family := Interface.normalizeBy step cells

theorem normalize_fixed (cells : Family) : step (normalize cells) = normalize cells :=
  Interface.normalizeBy_fixed step step_size cells

theorem normalize_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable (normalize cells) ↔ Packable cells :=
  Interface.normalizeBy_exact step step_keys step_exact unique

theorem normalize_poly : ComputableInPolyTime normalize F F :=
  Interface.normalizeBy_poly step step_poly (fun xs => (step_size xs).1)

theorem normalize_support (cells : Family) :
    Interface.step (normalize cells) = normalize cells ∧ prune (normalize cells) = normalize cells := by
  let out := normalize cells
  have reducing := (Interface.step_size out).1
  have filtering := (prune_size (Interface.step out)).1
  have fixed : prune (Interface.step out) = out := normalize_fixed cells
  rw [fixed] at filtering
  have unchanged := (Interface.step_size out).2 (Nat.le_antisymm reducing filtering)
  exact ⟨unchanged,by simpa only [unchanged] using fixed⟩

theorem empty_menu_rejects {cells : Family} (empty : cells.any (fun a => a.2.isEmpty) = true) :
    ¬ Packable cells := by
  obtain ⟨a,listed,no⟩ := List.any_eq_true.mp empty
  rintro ⟨pick,offered,_⟩
  have nil := List.isEmpty_iff.mp no
  exact List.not_mem_nil (nil ▸ offered a listed)

def split (cells : Family) : List Family := Components.components (normalize cells)

theorem split_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable cells ↔ ∀ block ∈ split cells, Packable block := by
  have keys : ((normalize cells).map Prod.fst).Nodup := by
    rw [normalize,Interface.normalizeBy_keys step step_keys]
    exact unique
  exact (normalize_exact unique).symm.trans (Components.components_exact keys)

theorem split_poly : ComputableInPolyTime split F FS := Components.components_poly.comp normalize_poly

theorem fromThreeSAT_split_exact (f : CNF Nat) :
    f ∈ ThreeSAT ↔ ∀ block ∈ split (family (HallProbe.Induced.fromThreeSAT f)), Packable block := by
  have unique : ((family (HallProbe.Induced.fromThreeSAT f)).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup (HallProbe.Induced.fromThreeSAT f)
  exact (BundleSelection.fromThreeSAT_exact f).trans (split_exact unique)

set_option maxHeartbeats 900000 in
theorem fromThreeSAT_split_poly :
    ComputableInPolyTime (fun f : CNF Nat => split (family (HallProbe.Induced.fromThreeSAT f))) encCNF FS := by
  have build : ComputableInPolyTime (fun f : CNF Nat => family (HallProbe.Induced.fromThreeSAT f)) encCNF F :=
    ComputableInPolyTime.comp' (f := family) (g := HallProbe.Induced.fromThreeSAT)
      family_poly HallProbe.Induced.fromThreeSAT_poly
  exact ComputableInPolyTime.comp' (f := split) (g := fun f => family (HallProbe.Induced.fromThreeSAT f))
    split_poly build

set_option maxHeartbeats 900000 in
theorem P_eq_NP_of_generated_block_decider (solve : Family → Bool)
    (cost : ComputableInPolyTime solve F encBool)
    (correct : ∀ f : CNF Nat, ∀ block ∈ split (family (HallProbe.Induced.fromThreeSAT f)),
      solve block = true ↔ Packable block)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have check : ComputableInPolyTime (fun blocks : List Family => blocks.all solve) FS encBool :=
    allWith (test := fun p : List Family × Family => solve p.2)
      (cost.comp (snd FS F)) id' id'
  let build (f : CNF Nat) := split (family (HallProbe.Induced.fromThreeSAT f))
  have machine : ComputableInPolyTime (fun f => (build f).all solve) encCNF encBool :=
    ComputableInPolyTime.comp' (f := fun blocks => blocks.all solve) (g := build)
      check fromThreeSAT_split_poly
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨fun f => (build f).all solve,machine,fun f => ?_⟩
  change f ∈ ThreeSAT ↔ (split (family (HallProbe.Induced.fromThreeSAT f))).all solve = true
  rw [List.all_eq_true,fromThreeSAT_split_exact f]
  exact ⟨fun h block hb => (correct f block hb).mpr (h block hb),
    fun h block hb => (correct f block hb).mp (h block hb)⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Support
