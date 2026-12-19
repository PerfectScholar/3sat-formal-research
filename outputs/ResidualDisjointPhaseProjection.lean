import ResidualSemanticPivotFactor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-! If the cofactor tails use four distinct names per cross pair, and each
name belongs to only one tail, no visible width-three CNF can encode the
local projection. Each cross pair needs its own clause. -/
namespace CanonicalResidual.SemanticPivotFactor.DisjointPhases

open Cslib.Logic.PL

set_option maxHeartbeats 4250000
set_option maxRecDepth 19500

def names (g : CNF Nat) : List Nat := g.flatten.map Prod.fst

def Separated (p : Banks) : Prop :=
  (∀ r ∈ p.1 ++ p.2,r.length = 2) ∧ (names (p.1 ++ p.2)).Nodup

abbrev PairIndex (p : Banks) := Fin p.1.length × Fin p.2.length

def tail (p : Banks) (ij : PairIndex p) : Clause Nat := p.1.get ij.1 ++ p.2.get ij.2

private theorem names_flatMap (g : CNF Nat) : names g = g.flatMap (List.map Prod.fst) := by
  rw [names,List.flatten_eq_flatMap,List.map_flatMap]
  rfl

private theorem left_names {p : Banks} (h : Separated p) : (names p.1).Nodup := by
  have nd : (names p.1 ++ names p.2).Nodup := by simpa [names,List.flatten_append] using h.2
  exact (List.nodup_append.mp nd).1

private theorem right_names {p : Banks} (h : Separated p) : (names p.2).Nodup := by
  have nd : (names p.1 ++ names p.2).Nodup := by simpa [names,List.flatten_append] using h.2
  exact (List.nodup_append.mp nd).2.1

private theorem cross_names {p : Banks} (h : Separated p) : List.Disjoint (names p.1) (names p.2) := by
  have nd : (names p.1 ++ names p.2).Nodup := by simpa [names,List.flatten_append] using h.2
  exact List.disjoint_left.mpr (fun x hl hr => (List.nodup_append.mp nd).2.2 x hl x hr rfl)

private theorem key_mem {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) {l : Literal Nat} (inside : l ∈ r) :
    l.1 ∈ names f := List.mem_map_of_mem (List.mem_flatten.mpr ⟨r,used,inside⟩)

private theorem within_apart {f : CNF Nat} (h : (names f).Nodup) {i j : Fin f.length} (ne : i ≠ j) :
    List.Disjoint ((f.get i).map Prod.fst) ((f.get j).map Prod.fst) := by
  rw [names_flatMap] at h
  have order := (List.nodup_flatMap.mp h).2
  rcases lt_or_gt_of_ne (fun eq : i.val = j.val => ne (Fin.ext eq)) with before | after
  · exact order.rel_getElem_of_lt i.isLt j.isLt before
  · exact (order.rel_getElem_of_lt j.isLt i.isLt after).symm

private theorem tail_sublist (p : Banks) (ij : PairIndex p) : List.Sublist (tail p ij) (p.1 ++ p.2).flatten := by
  rw [List.flatten_append]
  simpa only [tail,List.flatten_cons,List.flatten_nil,List.append_nil] using
    ((List.singleton_sublist.mpr (List.get_mem p.1 ij.1)).flatten).append
      ((List.singleton_sublist.mpr (List.get_mem p.2 ij.2)).flatten)

private theorem tail_nodup {p : Banks} (h : Separated p) (ij : PairIndex p) : (tail p ij).Nodup :=
  (h.2.sublist ((tail_sublist p ij).map Prod.fst)).of_map

theorem tail_width {p : Banks} (h : Separated p) (ij : PairIndex p) : (tail p ij).length = 4 := by
  rw [tail,List.length_append,h.1 _ (List.mem_append_left _ (List.get_mem _ _)),
    h.1 _ (List.mem_append_right _ (List.get_mem _ _))]

private def base (p : Banks) (v : Nat) : Bool :=
  ((((p.1 ++ p.2).flatten).find? (fun l => l.1 == v)).map Prod.snd).getD false

private theorem base_reads {p : Banks} (h : Separated p) {l : Literal Nat} (seen : l ∈ (p.1 ++ p.2).flatten) :
    base p l.1 = l.2 := by
  have nodup := h.2.of_map
  have inj := (List.nodup_map_iff_inj_on nodup).mp h.2
  unfold base
  cases hit : (p.1 ++ p.2).flatten.find? (fun t => t.1 == l.1) with
  | none =>
    have no := List.find?_eq_none.mp hit l seen
    simp at no
  | some t =>
    have key := beq_iff_eq.mp (List.find?_some (p := fun t : Literal Nat => t.1 == l.1) hit)
    have eq := inj t (List.mem_of_find?_eq_some hit) l seen key
    simp [eq]

def hole (p : Banks) (ij : PairIndex p) (v : Nat) : Bool :=
  if ((tail p ij).map Prod.fst).contains v then !base p v else base p v

private theorem hole_tail {p : Banks} (h : Separated p) (ij : PairIndex p)
    {l : Literal Nat} (used : l ∈ tail p ij) : hole p ij l.1 = !l.2 := by
  have on := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := Prod.fst) used)
  simp only [hole,on,ite_true,base_reads h ((tail_sublist p ij).subset used)]

private theorem hole_else {p : Banks} (h : Separated p) (ij : PairIndex p)
    {r : Clause Nat} (seen : r ∈ p.1 ++ p.2) {l : Literal Nat} (inside : l ∈ r)
    (away : l.1 ∉ (tail p ij).map Prod.fst) : hole p ij l.1 = l.2 := by
  have off : ((tail p ij).map Prod.fst).contains l.1 = false := by simpa using away
  simp only [hole,off,Bool.false_eq_true,ite_false,base_reads h (List.mem_flatten.mpr ⟨r,seen,inside⟩)]

private theorem missing_left {p : Banks} (h : Separated p) (ij : PairIndex p)
    {i : Fin p.1.length} (other : i ≠ ij.1) {l : Literal Nat} (inside : l ∈ p.1.get i) :
    l.1 ∉ (tail p ij).map Prod.fst := by
  intro found
  rw [tail,List.map_append,List.mem_append] at found
  rcases found with same | cross
  · exact List.disjoint_left.mp (within_apart (left_names h) other) (List.mem_map_of_mem inside) same
  · obtain ⟨t,used,key⟩ := List.mem_map.mp cross
    exact List.disjoint_left.mp (cross_names h) (key_mem (List.get_mem _ _) inside)
      (key ▸ key_mem (List.get_mem _ _) used)

private theorem missing_right {p : Banks} (h : Separated p) (ij : PairIndex p)
    {j : Fin p.2.length} (other : j ≠ ij.2) {l : Literal Nat} (inside : l ∈ p.2.get j) :
    l.1 ∉ (tail p ij).map Prod.fst := by
  intro found
  rw [tail,List.map_append,List.mem_append] at found
  rcases found with cross | same
  · obtain ⟨t,used,key⟩ := List.mem_map.mp cross
    exact List.disjoint_left.mp (cross_names h) (key ▸ key_mem (List.get_mem _ _) used)
      (key_mem (List.get_mem _ _) inside)
  · exact List.disjoint_left.mp (within_apart (right_names h) other) (List.mem_map_of_mem inside) same

private theorem hole_bad {p : Banks} (h : Separated p) (ij : PairIndex p) :
    ¬ (p.1.eval (hole p ij) = true ∨ p.2.eval (hole p ij) = true) := by
  have falsified {r : Clause Nat} (sub : r ⊆ tail p ij) : r.eval (hole p ij) ≠ true := by
    intro yes
    obtain ⟨l,inside,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have no := hole_tail h ij (sub inside)
    rw [on] at no
    cases bit : l.2 <;> simp [bit] at no
  intro model
  exact model.elim (fun left => falsified (fun _ used => List.mem_append_left _ used)
    ((CNF.eval_eq_true_iff ..).mp left _ (List.get_mem _ ij.1)))
    (fun right => falsified (fun _ used => List.mem_append_right _ used)
      ((CNF.eval_eq_true_iff ..).mp right _ (List.get_mem _ ij.2)))

private theorem repair_bank {f : CNF Nat} (nd : (names f).Nodup)
    (width : ∀ r ∈ f,r.length = 2) (a : Nat → Bool) (i : Fin f.length)
    {l : Literal Nat} (used : l ∈ f.get i)
    (other : ∀ j : Fin f.length,j ≠ i → ∀ u ∈ f.get j,a u.1 = u.2) :
    f.eval (Function.update a l.1 l.2) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r seen
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp seen
  by_cases same : j = i
  · subst j
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,Function.update_self ..⟩
  · have nonempty : f.get j ≠ [] := by
      intro no
      have len : (f.get j).length = 2 := width _ (List.get_mem f j)
      rw [no] at len
      contradiction
    obtain ⟨u,inside⟩ := List.exists_mem_of_ne_nil _ nonempty
    have away : u.1 ≠ l.1 := by
      intro eq
      exact List.disjoint_left.mp (within_apart nd same) (List.mem_map_of_mem inside)
        (eq.symm ▸ List.mem_map_of_mem used)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨u,inside,(Function.update_of_ne away ..).trans (other j same u inside)⟩

private theorem repair_hole {p : Banks} (h : Separated p) (ij : PairIndex p)
    {l : Literal Nat} (inside : l ∈ tail p ij) :
    p.1.eval (Function.update (hole p ij) l.1 l.2) = true ∨
    p.2.eval (Function.update (hole p ij) l.1 l.2) = true := by
  rcases List.mem_append.mp inside with left | right
  · apply Or.inl (repair_bank (left_names h) (fun r used => h.1 r (List.mem_append_left _ used))
      _ ij.1 left ?_)
    intro j ne u used
    exact hole_else h ij (List.mem_append_left _ (List.get_mem _ j)) used (missing_left h ij ne used)
  · apply Or.inr (repair_bank (right_names h) (fun r used => h.1 r (List.mem_append_right _ used))
      _ ij.2 right ?_)
    intro j ne u used
    exact hole_else h ij (List.mem_append_right _ (List.get_mem _ j)) used (missing_right h ij ne used)

theorem mandatory_tail {p : Banks} (h : Separated p) (g : CNF Nat)
    (exact_ : ∀ a : Nat → Bool,g.eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true)
    (ij : PairIndex p) : ∃ r ∈ g,r.eval (hole p ij) ≠ true ∧ tail p ij ⊆ r := by
  have absent : ¬ ∀ r ∈ g,r.eval (hole p ij) = true := by
    intro yes
    exact hole_bad h ij ((exact_ _).mp ((CNF.eval_eq_true_iff ..).mpr yes))
  push Not at absent
  obtain ⟨r,used,fails⟩ := absent
  refine ⟨r,used,fails,?_⟩
  intro l needed
  have repaired := (exact_ _).mpr (repair_hole h ij needed)
  have good := (CNF.eval_eq_true_iff ..).mp repaired r used
  obtain ⟨t,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
  have same : t.1 = l.1 := by
    by_contra away
    exact fails ((Clause.eval_eq_true_iff ..).mpr
      ⟨t,seen,by simpa only [Function.update_of_ne away] using yes⟩)
  have sign : t.2 = l.2 := by simpa [same] using yes.symm
  exact (Prod.ext same sign : t = l) ▸ seen

theorem width_four_required {p : Banks} (h : Separated p) (g : CNF Nat)
    (exact_ : ∀ a : Nat → Bool,g.eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true)
    (ij : PairIndex p) : ∃ r ∈ g,4 ≤ r.length := by
  obtain ⟨r,used,_,covers⟩ := mandatory_tail h g exact_ ij
  refine ⟨r,used,?_⟩
  rw [← tail_width h ij]
  exact (tail_nodup h ij).length_le_of_subset covers

theorem product_clause_lower {p : Banks} (h : Separated p) (g : CNF Nat)
    (exact_ : ∀ a : Nat → Bool,g.eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true) :
    p.1.length * p.2.length ≤ g.length := by
  classical
  choose row member bad keeps using mandatory_tail h g exact_
  let pick (ij : PairIndex p) : g.toFinset := ⟨row ij,List.mem_toFinset.mpr (member ij)⟩
  have injective : Function.Injective pick := by
    intro a b same
    have eq : row a = row b := congrArg Subtype.val same
    have no : (row a).eval (hole p b) ≠ true := eq.symm ▸ bad b
    apply Prod.ext
    · by_contra ne
      have width : (p.1.get a.1).length = 2 := h.1 _ (List.mem_append_left _ (List.get_mem _ a.1))
      obtain ⟨l,inside⟩ := List.exists_mem_of_ne_nil (p.1.get a.1) (by intro nil; rw [nil] at width; contradiction)
      exact no ((Clause.eval_eq_true_iff ..).mpr ⟨l,keeps a (List.mem_append_left _ inside),
        hole_else h b (List.mem_append_left _ (List.get_mem _ a.1)) inside (missing_left h b ne inside)⟩)
    · by_contra ne
      have width : (p.2.get a.2).length = 2 := h.1 _ (List.mem_append_right _ (List.get_mem _ a.2))
      obtain ⟨l,inside⟩ := List.exists_mem_of_ne_nil (p.2.get a.2) (by intro nil; rw [nil] at width; contradiction)
      exact no ((Clause.eval_eq_true_iff ..).mpr ⟨l,keeps a (List.mem_append_right _ inside),
        hole_else h b (List.mem_append_right _ (List.get_mem _ a.2)) inside (missing_right h b ne inside)⟩)
  have count := Fintype.card_le_of_injective pick injective
  have bound : p.1.length*p.2.length ≤ g.toFinset.card := by
    simpa only [PairIndex,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using count
  exact bound.trans (List.toFinset_card_le g)

theorem tryPivot_refuses {p : BoundedPivot.Input} (shape : Separated (phases p))
    (nonempty : Nonempty (PairIndex (phases p))) : tryPivot p = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro g hit
  unfold tryPivot at hit
  split at hit
  · rename_i check
    unfold tryPlan at hit
    dsimp only at hit
    split at hit
    · split at hit
      · rename_i width
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp check
        obtain ⟨ij⟩ := nonempty
        obtain ⟨r,used,large⟩ := width_four_required shape _ (factor_eval left right) ij
        have small := withinThree_exact.mp width r used
        omega
      · contradiction
    · contradiction
  · contradiction

end CanonicalResidual.SemanticPivotFactor.DisjointPhases
