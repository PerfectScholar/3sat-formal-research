import ResidualTwoTerminalActivatedBody

/-! Structural restriction lemmas used to replay only the already verified control bits first. -/
namespace CanonicalResidual.TrailRestriction

open Cslib.Logic.PL

theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    CNF.restrict (f ++ g) v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

theorem list_distribute (f g : CNF Nat) (ps : List (Literal Nat)) :
    CNF.restrictList (f ++ g) ps = f.restrictList ps ++ g.restrictList ps := by
  induction ps generalizing f g with
  | nil => rfl
  | cons l ls ih => simp only [CNF.restrictList_cons,restrict_append,ih]

theorem list_sublist {f g : CNF Nat} (sub : f.Sublist g) (ps : List (Literal Nat)) :
    (f.restrictList ps).Sublist (g.restrictList ps) := by
  induction ps generalizing f g with
  | nil => exact sub
  | cons l ls ih =>
    simp only [CNF.restrictList_cons]
    exact ih ((sub.filter _).map _)

theorem prefix_perm {xs ds : List (Literal Nat)} (unique : ds.Nodup) (sub : ds ⊆ xs) :
    ∃ rest, xs.Perm (ds ++ rest) := by
  induction ds generalizing xs with
  | nil => exact ⟨xs,List.Perm.refl _⟩
  | cons l ds ih =>
    obtain ⟨no,all⟩ := List.nodup_cons.mp unique
    have found := sub (List.mem_cons_self (a := l) (l := ds))
    have subTail : ds ⊆ xs.erase l := by
      intro w hw
      have ne : w ≠ l := fun eq => no (eq ▸ hw)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hw))
    obtain ⟨rest,order⟩ := ih all subTail
    exact ⟨rest,(List.perm_cons_erase found).trans (List.Perm.cons _ order)⟩

theorem list_perm {xs ys : List (Literal Nat)} (order : xs.Perm ys) (unique : (xs.map Prod.fst).Nodup)
    (f : CNF Nat) : f.restrictList xs = f.restrictList ys := by
  induction order generalizing f with
  | nil => rfl
  | cons l h ih =>
    simp only [CNF.restrictList_cons]
    exact ih (List.nodup_cons.mp unique).2 _
  | swap l r rest =>
    have distinct : r.1 ≠ l.1 := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
    simp only [CNF.restrictList_cons]
    rw [Probe.restrict_comm f distinct]
  | trans left right ih₀ ih₁ =>
    exact (ih₀ unique f).trans (ih₁ ((left.map Prod.fst).nodup_iff.mp unique) f)

theorem list_append (f : CNF Nat) (head tail : List (Literal Nat)) :
    f.restrictList (head ++ tail) = (f.restrictList head).restrictList tail := by
  simp [CNF.restrictList,List.foldl_append]

private theorem list_empty (ps : List (Literal Nat)) : CNF.restrictList [] ps = [] := by
  induction ps with
  | nil => rfl
  | cons l rest ih => simpa only [CNF.restrictList_cons,show CNF.restrict [] l.1 l.2 = [] from rfl] using ih

theorem singleton_consumed {r : Clause Nat} {ps : List (Literal Nat)} (unique : (ps.map Prod.fst).Nodup)
    {l : Literal Nat} (inRow : l ∈ r) (inTrail : l ∈ ps) : CNF.restrictList [r] ps = [] := by
  rw [list_perm (List.perm_cons_erase inTrail) unique,CNF.restrictList_cons]
  have gone : CNF.restrict [r] l.1 l.2 = [] := by simp [CNF.restrict,inRow]
  rw [gone,list_empty]

theorem satisfied_rows_consumed (f : CNF Nat) {ps : List (Literal Nat)} (unique : (ps.map Prod.fst).Nodup)
    (all : ∀ r ∈ f, ∃ l ∈ r, l ∈ ps) : f.restrictList ps = [] := by
  induction f with
  | nil => exact list_empty ps
  | cons r rs ih =>
    obtain ⟨l,hr,hs⟩ := all r List.mem_cons_self
    have tail := ih (fun q h => all q (List.mem_cons_of_mem _ h))
    change CNF.restrictList ([r] ++ rs) ps = []
    rw [list_distribute,singleton_consumed unique hr hs,tail,List.nil_append]

theorem restrict_relabel {name : Nat → Nat} (injective : Function.Injective name)
    (f : CNF Nat) (v : Nat) (b : Bool) :
    (f.relabel name).restrict (name v) b = (f.restrict v b).relabel name := by
  have check (r : Clause Nat) (s : Bool) : (name v,s) ∈ r.relabel name ↔ (v,s) ∈ r := by
    change _ ∈ r.map (fun l => (name l.1,l.2)) ↔ _
    constructor
    · intro h
      obtain ⟨⟨w,t⟩,found,eq⟩ := List.mem_map.mp h
      obtain ⟨hw,ht⟩ := Prod.mk.inj eq
      exact (injective hw) ▸ ht ▸ found
    · exact fun h => List.mem_map_of_mem (f := fun l : Literal Nat => (name l.1,l.2)) h
  have trim (r : Clause Nat) : (r.relabel name).filter (· ≠ (name v,!b)) =
      Clause.relabel name (r.filter (· ≠ (v,!b))) := by
    simp only [Clause.relabel,List.filter_map]
    congr 1
    apply List.filter_congr
    rintro ⟨w,s⟩ _
    cases s <;> cases b <;> simp [Prod.map,injective.eq_iff]
  simp only [CNF.restrict,CNF.relabel,List.filter_map,List.map_map,Function.comp_def,check,trim]

end CanonicalResidual.TrailRestriction
