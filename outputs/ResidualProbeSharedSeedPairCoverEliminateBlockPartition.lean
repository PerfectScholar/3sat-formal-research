import ResidualProbeSharedSeedPairCoverEliminateBlockOrder
import ResidualProbeSharedSeedPairCoverSeparatorWitness

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks

open Cslib.Logic.PL Cslib.Complexity
open CoverEliminate.Scope (Scopes erase)
open SeparatorWitness (Tied)

def star (r : List Nat) : Edges :=
  match r with
  | [] => []
  | h::tail => (h::tail).map (fun x => (h,x))

def supportEdges (ss : Scopes) : Edges := ss.flatMap star

def groups (ss : Scopes) : List (List Nat) := CoverAdditive.parts (supportEdges ss) (Scope.names ss)

def blockScopes (ss : Scopes) (r : List Nat) : Scopes :=
  ss.filter (fun scope => !scope.isEmpty && scope.all r.contains)

def blocks (ss : Scopes) : List Scopes := (groups ss).map (blockScopes ss)

theorem star_size (r : List Nat) : (star r).length = r.length := by cases r <;> simp [star]

theorem support_size (ss : Scopes) : (supportEdges ss).length = (ss.map List.length).sum := by
  induction ss with
  | nil => rfl
  | cons r rest prior => simp [supportEdges,List.flatMap_cons,star_size] at prior ⊢

theorem mem_blockScopes {ss : Scopes} {p r : List Nat} :
    r ∈ blockScopes ss p ↔ r ∈ ss ∧ r ≠ [] ∧ r ⊆ p := by
  simp [blockScopes,List.all_eq_true]
  exact fun _ _ => ⟨fun all _ h => all _ h,fun sub _ h => sub h⟩

private theorem star_tied (g : Edges) (h : Nat) (xs : List Nat)
    (edges : ∀ x ∈ xs, (h,x) ∈ g) : Tied g (xs ++ [h]) := by
  induction xs with
  | nil => exact .single h
  | cons x rest ih =>
    exact .attach (ih (fun v hv => edges v (List.mem_cons_of_mem _ hv)))
      ⟨h,List.mem_append_right _ List.mem_cons_self,.inl (edges _ List.mem_cons_self)⟩

theorem each_scope_group {ss : Scopes} {r : List Nat} (row : r ∈ ss) (filled : r ≠ []) :
    ∃ p ∈ groups ss, r ⊆ p := by
  cases r with
  | nil => contradiction
  | cons h rest =>
    have edge (x : Nat) (hx : x ∈ rest) : (h,x) ∈ supportEdges ss :=
      List.mem_flatMap.mpr ⟨h::rest,row,List.mem_map_of_mem (List.mem_cons_of_mem _ hx)⟩
    have inside : rest ++ [h] ⊆ Scope.names ss := by
      intro x hx
      apply Scope.mem_names.mpr
      refine ⟨h::rest,row,?_⟩
      rcases List.mem_append.mp hx with tl | single
      · exact List.mem_cons_of_mem _ tl
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp single))
    obtain ⟨p,hp,sub⟩ := SeparatorWitness.tied_part (List.nodup_dedup _) (star_tied _ h rest edge) inside
    exact ⟨p,hp,fun _ hx => (List.mem_cons.mp hx).elim
      (fun eq => sub (List.mem_append_right _ (List.mem_singleton.mpr eq)))
      (fun restX => sub (List.mem_append_left _ restX))⟩

theorem blocks_together (ss : Scopes) (x y : Nat) :
    Together ss x y ↔ Together (blocks ss).flatten x y := by
  constructor
  · rintro ⟨r,hr,hx,hy⟩
    obtain ⟨p,hp,sub⟩ := each_scope_group hr (List.ne_nil_of_mem hx)
    exact ⟨r,List.mem_flatten.mpr ⟨blockScopes ss p,List.mem_map_of_mem hp,
      mem_blockScopes.mpr ⟨hr,List.ne_nil_of_mem hx,sub⟩⟩,hx,hy⟩
  · rintro ⟨r,hr,hx,hy⟩
    obtain ⟨b,hb,on⟩ := List.mem_flatten.mp hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨r,(mem_blockScopes.mp on).1,hx,hy⟩

theorem blocks_disjoint (ss : Scopes) : (blocks ss).Pairwise Disjoint := by
  apply List.pairwise_map.mpr
  apply (CoverAdditive.parts_separated (g := supportEdges ss) (List.nodup_dedup _)).imp
  intro a b divided x hx hy
  obtain ⟨left,there,used⟩ := Scope.mem_names.mp hx
  obtain ⟨right,over,active⟩ := Scope.mem_names.mp hy
  exact (Finset.disjoint_left.mp divided.apart)
    (List.mem_toFinset.mpr ((mem_blockScopes.mp there).2.2 used))
    (List.mem_toFinset.mpr ((mem_blockScopes.mp over).2.2 active))

theorem block_name_count (ss : Scopes) : ((blocks ss).map (fun b => (Scope.names b).length)).sum =
    (Scope.names ss).length := by
  have noRepeat (parts : List Scopes) (away : parts.Pairwise Disjoint) :
      (parts.flatMap Scope.names).Nodup := by
    induction parts with
    | nil => simp
    | cons a rest ih =>
      have separated := List.pairwise_cons.mp away
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨List.nodup_dedup _,ih separated.2,?_⟩
      intro x hx y hy eq
      subst y
      obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hy
      exact separated.1 b hb x hx h
  have shared (x : Nat) : x ∈ (blocks ss).flatMap Scope.names ↔ x ∈ Scope.names ss := by
    rw [names_self,blocks_together]
    simp only [List.mem_flatMap,Together,Scope.mem_names,List.mem_flatten]
    constructor
    · rintro ⟨b,hb,r,hr,hx⟩
      exact ⟨r,⟨b,hb,hr⟩,hx,hx⟩
    · rintro ⟨r,⟨b,hb,hr⟩,hx,_⟩
      exact ⟨b,hb,r,hr,hx⟩
  rw [← List.length_flatMap]
  exact Nat.le_antisymm ((noRepeat _ (blocks_disjoint ss)).length_le_of_subset (fun _ h => (shared _).mp h))
    ((List.nodup_dedup _).length_le_of_subset (fun _ h => (shared _).mpr h))

def combine (offers : List (Option (List Nat))) : Option (List Nat) :=
  if offers.all Option.isSome then some (offers.flatMap (fun v => v.getD [])) else none

theorem combine_cons (head : Option (List Nat)) (rest : List (Option (List Nat))) :
    combine (head :: rest) = head.bind (fun a => (combine rest).map (a ++ ·)) := by
  cases head with
  | none => simp [combine]
  | some a =>
    cases flag : rest.all Option.isSome <;> simp [combine,flag]

def blockSchedule (width : Nat) (ss : Scopes) : Option (List Nat) :=
  combine ((blocks ss).map (repair width))

private theorem combine_valid {width : Nat} {parts : List Scopes} {order : List Nat}
    (aside : parts.Pairwise Disjoint) (built : combine (parts.map (repair width)) = some order) :
    Schedules width parts.flatten order := by
  induction parts generalizing order with
  | nil =>
    have eq : [] = order := by simpa [combine] using built
    subst order
    exact ⟨[],.nil [],rfl⟩
  | cons a tail ih =>
    have apart := List.pairwise_cons.mp aside
    rw [List.map_cons,combine_cons] at built
    cases ha : repair width a with
    | none => simp [ha] at built
    | some first =>
      cases ht : combine (tail.map (repair width)) with
      | none => simp [ha,ht] at built
      | some last =>
        have same : first ++ last = order := by simpa [ha,ht] using built
        rw [← same,List.flatten_cons]
        apply Schedules.join (repair_valid ha) (ih apart.2 ht)
        intro x hx hy
        obtain ⟨r,hr,inR⟩ := Scope.mem_names.mp hy
        obtain ⟨block,hb,here⟩ := List.mem_flatten.mp hr
        exact apart.1 block hb x hx (Scope.mem_names.mpr ⟨r,here,inR⟩)

theorem blockSchedule_valid {width : Nat} {ss : Scopes} {order : List Nat}
    (built : blockSchedule width ss = some order) : Schedules width ss order :=
  (combine_valid (blocks_disjoint ss) built).congr (fun x y => (blocks_together ss x y).symm)

def solve (limit width : Nat) (ts : Network) : Option Bool :=
  (blockSchedule width (erase ts)).bind (fun order => Order.answer limit width order ts)

theorem solve_exact {limit width : Nat} {ts : Network} {b : Bool}
    (found : solve limit width ts = some b) : b = true ↔ Within limit ts := by
  cases planned : blockSchedule width (erase ts) with
  | none => simp [solve,planned] at found
  | some order => exact Order.answer_exact (by simpa only [solve,planned,Option.bind_some] using found)

theorem solve_available (limit width : Nat) (ts : Network) :
    (solve limit width ts).isSome = (blockSchedule width (erase ts)).isSome := by
  cases h : blockSchedule width (erase ts) with
  | none => simp [solve,h]
  | some order =>
    obtain ⟨b,out⟩ := (blockSchedule_valid h).answer (limit := limit) (ts := ts) rfl
    simp [solve,h,out]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
