import ResidualConditionalPartitionTransversalMatching
import CslibFrontier.Foundations.Data.List.Lookup

/-! Connect the executable row-major incidence word to the two partitions.
A valid set of old variable names gives a perfect matching in that word. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Complexity.BipartitePerfectMatching (adj graph)
open Cslib.Algorithms.Lean.MaxFlow (IsMatching)

set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

def axis (s : Switch) (b : Bool) : List Tag :=
  if b then (incidence s).2.2 else (incidence s).2.1

abbrev blockCount (s : Switch) := (axis s false).length

def blockGraph (s : Switch) : Fin (blockCount s) × Fin (blockCount s) → Bool :=
  graph (matrix (incidence s)) (blockCount s)

theorem mem_axis {s : Switch} {b : Bool} {t : Tag} :
    t ∈ axis s b ↔ ∃ u ∈ names s,tagAt s b u = t := by
  cases b <;> simp [axis,incidence,List.map_map,Function.comp_def]

theorem axis_nodup (s : Switch) (b : Bool) : (axis s b).Nodup := by
  cases b <;> exact List.nodup_dedup _

theorem axis_size_of_valid {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool) :
    (axis s b).length = ks.dedup.length := by
  have unique : (ks.dedup.map (tagAt s b)).Nodup :=
    List.Nodup.map_on (fun u hu v hv eq => ok.2.2 b u v
      (List.mem_dedup.mp hu) (List.mem_dedup.mp hv) eq) (List.nodup_dedup _)
  have perm : (axis s b).Perm (ks.dedup.map (tagAt s b)) := by
    apply (List.perm_ext_iff_of_nodup (axis_nodup s b) unique).mpr
    intro t
    constructor
    · intro present
      obtain ⟨u,used,rfl⟩ := mem_axis.mp present
      obtain ⟨v,kept,same⟩ := ok.2.1 b u used
      exact List.mem_map.mpr ⟨v,List.mem_dedup.mpr kept,same⟩
    · intro present
      obtain ⟨v,used,rfl⟩ := List.mem_map.mp present
      exact mem_axis.mpr ⟨v,ok.1 (List.mem_dedup.mp used),rfl⟩
  simpa only [List.length_map] using perm.length_eq

theorem balanced_axis_sizes {s : Switch} {ks : Keys} (ok : Valid s ks) :
    (axis s true).length = blockCount s :=
  (axis_size_of_valid ok true).trans (axis_size_of_valid ok false).symm

theorem edgeAt_exact {s : Switch} {l r : Tag} {u : Nat}
    (found : edgeAt ((incidence s).1,l,r) = some u) :
    u ∈ names s ∧ tagAt s false u = l ∧ tagAt s true u = r := by
  unfold edgeAt at found
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp found
  have keys := beq_iff_eq.mp (List.find?_some
    (p := fun e : Edge => e.2 == (l,r)) he)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp
    (show e ∈ (names s).map (fun v => (v,tagAt s false v,tagAt s true v)) from List.mem_of_find?_eq_some he)
  exact ⟨hv,congrArg Prod.fst keys,congrArg Prod.snd keys⟩

private theorem edge_exists {s : Switch} {l r : Tag} {u : Nat} (used : u ∈ names s)
    (hl : tagAt s false u = l) (hr : tagAt s true u = r) :
    (edgeAt ((incidence s).1,l,r)).isSome = true := by
  have there : (u,l,r) ∈ (incidence s).1 := List.mem_map.mpr ⟨u,used,by rw [hl,hr]⟩
  unfold edgeAt
  generalize h : (incidence s).1.find? (fun e : Edge => e.2 == (l,r)) = out
  cases out
  · exact ((List.find?_eq_none.mp h) _ there (by simp)).elim
  · rfl

private theorem read_flat {α β γ : Type} (left : List α) (right : List β)
    (f : α → β → γ) (a : α) (b : β) (fallback : γ)
    {i j : Nat} (li : i < left.length) (rj : j < right.length) :
    (left.flatMap (fun u => right.map (f u))).getD (j+right.length*i) fallback =
      f (left.getD i a) (right.getD j b) := by
  induction left generalizing i with
  | nil => simp at li
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.mul_zero,Nat.add_zero,List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by simpa only [List.length_map] using rj)]
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using rj),List.getElem_map,
        List.getD_eq_getElem _ _ rj]
    | succ i =>
      simp only [List.flatMap_cons,List.getD_cons_succ]
      have after : (right.map (f x)).length ≤ j + right.length * (i+1) := by
        simp only [List.length_map,Nat.mul_succ]
        omega
      rw [List.getD_append_right _ _ _ _ after]
      have index : j+right.length*(i+1)-(right.map (f x)).length = j+right.length*i := by
        simp only [List.length_map,Nat.mul_succ]
        omega
      rw [index]
      exact ih (by simpa using li)

theorem square_data_read (d : Data) (same : d.2.2.length = d.2.1.length)
    (i j : Fin d.2.1.length) :
    graph (matrix d) d.2.1.length (i,j) =
      (edgeAt (d.1,d.2.1.getD i (false,0),d.2.2.getD j (false,0))).isSome := by
  unfold graph adj matrix
  have idx : (j : Nat) + d.2.1.length * i = (j : Nat) + d.2.2.length * i := by rw [same]
  rw [idx]
  exact read_flat _ _ (fun l r => (edgeAt (d.1,l,r)).isSome)
    (false,0) (false,0) false i.isLt (same.symm ▸ j.isLt)

def axisValue (s : Switch) (b : Bool) (i : Nat) : Tag := (axis s b).getD i (false,0)

theorem blockGraph_eval (s : Switch) (same : (axis s true).length = blockCount s)
    (i j : Fin (blockCount s)) :
    blockGraph s (i,j) =
      (edgeAt ((incidence s).1,axisValue s false i,axisValue s true j)).isSome := by
  unfold blockGraph graph adj matrix axisValue
  have idx : (j : Nat) + blockCount s * i = (j : Nat) + ((incidence s).2.2).length * i := by
    change _ = (j : Nat) + (axis s true).length * i
    rw [same]
  rw [idx]
  exact read_flat _ _ (fun l r => (edgeAt ((incidence s).1,l,r)).isSome)
    (false,0) (false,0) false i.isLt (same.symm ▸ j.isLt)

theorem axisValue_mem (s : Switch) (b : Bool) {i : Nat} (h : i < (axis s b).length) :
    axisValue s b i ∈ axis s b := by
  unfold axisValue
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem axisValue_injective {s : Switch} {b : Bool} {i j : Nat}
    (hi : i < (axis s b).length) (hj : j < (axis s b).length)
    (eq : axisValue s b i = axisValue s b j) : i = j := by
  exact ((axis_nodup s b).getD_inj hi hj).mp eq

theorem reference_matching {s : Switch} {ks : Keys} (ok : Valid s ks) :
    ∃ M : Finset (Fin (blockCount s) × Fin (blockCount s)), IsMatching (blockGraph s) M ∧ M.card = blockCount s := by
  classical
  have same := balanced_axis_sizes ok
  have leads (i : Fin (blockCount s)) : ∃ w ∈ ks, tagAt s false w = axisValue s false i := by
    obtain ⟨u,used,tag⟩ := mem_axis.mp (axisValue_mem s false i.isLt)
    obtain ⟨w,kept,matched⟩ := ok.2.1 false u used
    exact ⟨w,kept,matched.trans tag⟩
  choose ref kept tag using leads
  have seen (i : Fin (blockCount s)) : tagAt s true (ref i) ∈ axis s true :=
    mem_axis.mpr ⟨ref i,ok.1 (kept i),rfl⟩
  let partner (i : Fin (blockCount s)) : Fin (blockCount s) :=
    ⟨(axis s true).idxOf (tagAt s true (ref i)),
      (List.idxOf_lt_length_iff.mpr (seen i)).trans_le (Nat.le_of_eq same)⟩
  have rightTag (i : Fin (blockCount s)) :
      axisValue s true (partner i) = tagAt s true (ref i) :=
    List.getD_idxOf (seen i) (false,0)
  have injective : Function.Injective partner := by
    intro i j eq
    have right : tagAt s true (ref i) = tagAt s true (ref j) := by
      rw [← rightTag i,← rightTag j,eq]
    have chosen : ref i = ref j := ok.2.2 true _ _ (kept i) (kept j) right
    have left : axisValue s false i = axisValue s false j := by
      rw [← tag i,← tag j,chosen]
    exact Fin.ext (axisValue_injective i.isLt j.isLt left)
  let f (i : Fin (blockCount s)) := (i,partner i)
  let M := Finset.univ.image f
  have card : M.card = blockCount s := by
    rw [Finset.card_image_of_injective _ (fun i j eq => congrArg Prod.fst eq),Finset.card_univ,Fintype.card_fin]
  refine ⟨M,⟨?_,?_,?_⟩,card⟩
  · intro edge present
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp present
    change blockGraph s (i,partner i) = true
    rw [blockGraph_eval s same i (partner i),rightTag]
    exact edge_exists (ok.1 (kept i)) (tag i) rfl
  · intro u v w one two
    obtain ⟨i,_,e₁⟩ := Finset.mem_image.mp one
    obtain ⟨j,_,e₂⟩ := Finset.mem_image.mp two
    have eq : i = j := (congrArg Prod.fst e₁).trans (congrArg Prod.fst e₂).symm
    subst j
    exact (congrArg Prod.snd e₁).symm.trans (congrArg Prod.snd e₂)
  · intro u w v one two
    obtain ⟨i,_,e₁⟩ := Finset.mem_image.mp one
    obtain ⟨j,_,e₂⟩ := Finset.mem_image.mp two
    have eq := injective ((congrArg Prod.snd e₁).trans (congrArg Prod.snd e₂).symm)
    subst j
    exact (congrArg Prod.fst e₁).symm.trans (congrArg Prod.fst e₂)

end CanonicalResidual.ConditionalPartitionParity.Transversal
