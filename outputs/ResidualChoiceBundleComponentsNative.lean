import ResidualChoiceBundleComponents
import ResidualChoiceBundleReductionNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encFamily
private abbrev G := encPair encUnary (encOption encUnary)
private abbrev C := encSum encNat encVertex
private abbrev B := encList C
private abbrev M := encList B
private abbrev A := encPair G M
private abbrev FS := encList F

private theorem flattenMenu_poly : ComputableInPolyTime (fun bs : List Bundle => bs.flatten) M B :=
  (flatMapWithInput (f := fun (_ : List Bundle) b => b) id' (snd M B)).of_enc_eq
    (fun bs => by simp [List.flatMap_def])

theorem resources_poly : ComputableInPolyTime resources F B :=
  flatMapWithInput (f := fun (_ : Family) (a : Cell) => a.2.flatten) id'
    (flattenMenu_poly.comp (snd F A).snd')

private theorem touches_poly : ComputableInPolyTime (fun p : Cell × Family => touches p.1 p.2)
    (encPair A F) encBool := by
  let input := encPair A F
  let ctx := fst input C
  let c := snd input C
  exact anyWithInput (test := fun (p : Cell × Family) (c : Color) => (resources p.2).contains c)
    (flattenMenu_poly.comp (fst A F).snd') (contains (resources_poly.comp ctx.snd') c)

theorem merge_poly : ComputableInPolyTime (fun p : List Family × Cell => merge p.1 p.2)
    (encPair FS A) FS := by
  let input := encPair FS A
  let ctx := fst input F
  let b := snd input F
  have touching := touches_poly.comp (ctx.snd'.prod b)
  have yes := filterWithInput (test := fun (p : List Family × Cell) (f : Family) => touches p.2 f)
    (fst FS A) touching
  have no := filterWithInput (test := fun (p : List Family × Cell) (f : Family) => !touches p.2 f)
    (fst FS A) (bool_not.comp touching)
  have flatten : ComputableInPolyTime (fun bs : List Family => bs.flatten) FS F :=
    (flatMapWithInput (f := fun (_ : List Family) b => b) id' (snd FS F)).of_enc_eq
      (fun bs => by simp [List.flatMap_def])
  exact cons' (cons' (snd FS A) (flatten.comp yes)) no

private theorem block_length (cells : Family) (blocks : List Family) :
    (cells.foldl merge blocks).length ≤ blocks.length + cells.length := by
  induction cells generalizing blocks with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons]
    have h : (merge blocks a).length ≤ blocks.length + 1 := by
      simpa [merge,Nat.add_comm] using Nat.succ_le_succ (List.length_filter_le (fun b => !touches a b) blocks)
    have next := ih (merge blocks a)
    simp only [List.length_cons]
    omega

private theorem encoded_flatten {α : Type} (enc : α ↪ List Bool) (blocks : List (List α)) :
    (encList (encList enc) blocks).length = 2 * (encList enc blocks.flatten).length + blocks.length := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    simp only [encList_cons,List.length_append,length_frame,List.flatten_cons,encList_append,List.length_cons,ih]
    omega

private theorem encoded_perm {α : Type} (enc : α ↪ List Bool) {a b : List α} (same : a.Perm b) :
    (encList enc a).length = (encList enc b).length := by
  have words : (a.flatMap (frame ∘ enc)).Perm (b.flatMap (frame ∘ enc)) :=
    same.flatMap (fun _ _ => List.Perm.refl _)
  exact words.length_eq

theorem components_size (cells : Family) : (FS (components cells)).length ≤ 3 * (F cells).length := by
  have content := encoded_perm A (components_perm cells)
  have count : (components cells).length ≤ cells.length := by simpa [components] using block_length cells []
  have base := SizedListEncoding.length_le (encA := A) (encL := F) cells
  change cells.length ≤ (encList A cells).length at base
  change (encList (encList A) (components cells)).length ≤ 3 * (encList A cells).length
  rw [encoded_flatten,content]
  omega

theorem components_poly : ComputableInPolyTime components F FS := by
  have built (cells : Family) (i : Nat) : (FS (components (cells.take i))).length ≤ 3 * (F cells).length :=
    (components_size (cells.take i)).trans (Nat.mul_le_mul_left _ (length_encList_sublist A (List.take_sublist i cells)))
  refine foldl (encA := A) (encL := F) (encBA := encPair FS A) (encS := encPair F FS)
    (encO := encOption (encPair F FS)) (step := merge)
    (id' (encIn := F)) (const (encOut := FS) []) merge_poly
    (L := fun n => 7*n+1) (by fun_prop) ?_ ?_ ?_
  · intro cells
    have base := SizedListEncoding.length_le (encA := A) (encL := F) cells
    omega
  · intro cells i inside
    have next := SizedListEncoding.length_elem_le (encA := A) (encL := F) cells cells[i] (List.getElem_mem inside)
    have prior := built cells i
    change (encPair FS A (components (cells.take i), cells[i])).length ≤ _
    rw [length_encPair]
    change 2 * (FS (components (cells.take i))).length + 1 + (A cells[i]).length ≤ 7 * (F cells).length + 1
    omega
  · intro cells i _
    have tail := length_encList_sublist A (List.drop_sublist i cells)
    have prior := built cells i
    change (encPair F FS (cells.drop i, components (cells.take i))).length ≤ _
    rw [length_encPair]
    change (F (cells.drop i)).length ≤ (F cells).length at tail
    change 2 * (F (cells.drop i)).length + 1 + (FS (components (cells.take i))).length ≤ 7 * (F cells).length + 1
    omega

def split (cells : Family) : List Family := components (Interface.normalize cells)

theorem split_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable cells ↔ ∀ block ∈ split cells, Packable block := by
  have keys : ((Interface.normalize cells).map Prod.fst).Nodup := by
    rwa [Interface.normalize_keys]
  exact (Interface.normalize_exact unique).symm.trans (components_exact keys)

theorem split_poly : ComputableInPolyTime split F FS := components_poly.comp Interface.normalize_poly

theorem fromThreeSAT_split_exact (f : CNF Nat) :
    f ∈ ThreeSAT ↔ ∀ block ∈ split (family (HallProbe.Induced.fromThreeSAT f)), Packable block := by
  have unique : ((family (HallProbe.Induced.fromThreeSAT f)).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup (HallProbe.Induced.fromThreeSAT f)
  exact (BundleSelection.fromThreeSAT_exact f).trans (split_exact unique)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
