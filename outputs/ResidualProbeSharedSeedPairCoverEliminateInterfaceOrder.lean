import ResidualProbeSharedSeedPairCoverEliminateHeldOrder

/-! Close a private elimination order by handling the retained interface last. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface

open Cslib.Logic.PL Cslib.Complexity
open CoverEliminate.Scope (Scopes erase)
open Blocks (Walk Schedules trim names_self together_trim boundary_iff)

theorem close {width : Nat} {ss : Scopes} {held : List Nat}
    (onlyHeld : Scope.names ss ⊆ held) (allHere : held ⊆ Scope.names ss)
    (distinct : held.Nodup) (small : held.length ≤ width + 1) :
    Schedules width ss held := by
  induction held generalizing ss with
  | nil =>
    exact ⟨ss,.nil ss,List.eq_nil_iff_forall_not_mem.mpr (fun x hx => List.not_mem_nil (onlyHeld hx))⟩
  | cons v rest ih =>
    have active := allHere List.mem_cons_self
    obtain ⟨different,tailDistinct⟩ := List.nodup_cons.mp distinct
    have fits : (Scope.boundary ss v).length ≤ width := by
      have into : Scope.boundary ss v ⊆ rest := by
        intro x hx
        have seen := onlyHeld (Scope.boundary_inside ss v hx)
        exact (List.mem_cons.mp seen).resolve_left (boundary_iff.mp hx).2
      have count := (Scope.boundary_nodup ss v).length_le_of_subset into
      simp only [List.length_cons] at small
      omega
    have left : Scope.names (trim ss v) ⊆ rest := by
      intro x hx
      have seen := onlyHeld (Blocks.trim_inside hx)
      exact (List.mem_cons.mp seen).resolve_left (together_trim.mp (names_self.mp hx)).1
    have right : rest ⊆ Scope.names (trim ss v) := by
      intro x hx
      have ne : x ≠ v := fun h => different (h ▸ hx)
      have seen := names_self.mp (allHere (List.mem_cons_of_mem _ hx))
      exact names_self.mpr (together_trim.mpr ⟨ne,ne,.inl seen⟩)
    obtain ⟨out,path,empty⟩ := ih left right tailDistinct (by simp only [List.length_cons] at small; omega)
    exact ⟨out,.step active fits path,empty⟩

theorem complete {held : List Nat} {width : Nat} {ss : Scopes} {order : List Nat}
    (path : Held.PrivateSchedule held width ss order) (active : held ⊆ Scope.names ss)
    (distinct : held.Nodup) (small : held.length ≤ width + 1) :
    Schedules width ss (order ++ held) := by
  obtain ⟨mid,walk,avoids,closed⟩ := path
  have stays : held ⊆ Scope.names mid := by
    intro x hx
    exact Held.walk_retains walk (active hx) (fun tried => avoids x tried hx)
  obtain ⟨out,finish,empty⟩ := close closed stays distinct small
  exact ⟨out,walk.append finish,empty⟩

def fits (width : Nat) (ss : Scopes) (held : List Nat) : Bool :=
  decide (held.length ≤ width + 1) && held.all (Scope.names ss).contains

theorem fits_iff {width : Nat} {ss : Scopes} {held : List Nat} :
    fits width ss held = true ↔ held.length ≤ width + 1 ∧ held ⊆ Scope.names ss := by
  simp [fits,List.all_eq_true]
  exact fun _ => Iff.rfl

def atInterface (width : Nat) (ss : Scopes) (held : List Nat) : Option (List Nat) :=
  let selected := held.dedup
  if fits width ss selected then
    (Held.privateOrder selected width ss).map (· ++ selected)
  else none

theorem atInterface_valid {width : Nat} {ss : Scopes} {held order : List Nat}
    (built : atInterface width ss held = some order) : Schedules width ss order := by
  change (if fits width ss held.dedup then
    (Held.privateOrder held.dedup width ss).map (· ++ held.dedup) else none) = some order at built
  split at built <;> rename_i permitted
  · cases ready : Held.privateOrder held.dedup width ss with
    | none => simp [ready] at built
    | some first =>
      have equal : first ++ held.dedup = order := by simpa [ready] using built
      obtain ⟨small,active⟩ := fits_iff.mp permitted
      exact equal ▸ complete (Held.privateOrder_valid ready) active (List.nodup_dedup _) small
  · contradiction

theorem atInterface_ready (width : Nat) (ss : Scopes) (held : List Nat) :
    (atInterface width ss held).isSome = true ↔
      (held.dedup.length ≤ width + 1 ∧ held.dedup ⊆ Scope.names ss) ∧
        ∀ b ∈ Held.blocks held.dedup ss, (Held.repair held.dedup width b).isSome = true := by
  rw [← fits_iff,← Held.privateOrder_ready]
  cases h : fits width ss held.dedup <;> simp [atInterface,h]

def extend (names chosen : List Nat) : List (List Nat) :=
  (names.filter fun x => chosen.all fun y => decide (x < y)).map (fun x => x :: chosen)

def candidates : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, names => (candidates k names).flatMap (extend names)

theorem candidates_spec {k : Nat} {names chosen : List Nat} :
    chosen ∈ candidates k names ↔
      chosen.length = k ∧ chosen ⊆ names ∧ chosen.Pairwise (· < ·) := by
  induction k generalizing chosen with
  | zero =>
    cases chosen with
    | nil => simp [candidates]
    | cons => simp [candidates]
  | succ k ih =>
    rw [candidates,List.mem_flatMap]
    constructor
    · rintro ⟨tail,old,new⟩
      obtain ⟨len,sub,sorted⟩ := ih.mp old
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp new
      obtain ⟨used,first⟩ := List.mem_filter.mp hx
      refine ⟨by simp [len],?_,List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
      · intro y here
        exact (List.mem_cons.mp here).elim (fun eq => eq ▸ used) (fun tail => sub tail)
      · intro y hy
        exact of_decide_eq_true ((List.all_eq_true.mp first) y hy)
    · rintro ⟨len,sub,sorted⟩
      cases chosen with
      | nil => simp at len
      | cons x tail =>
        obtain ⟨first,inOrder⟩ := List.pairwise_cons.mp sorted
        have lenTail := Nat.succ.inj len
        refine ⟨tail,ih.mpr ⟨lenTail,fun y hy => sub (List.mem_cons_of_mem _ hy),inOrder⟩,?_⟩
        apply List.mem_map.mpr
        exact ⟨x,List.mem_filter.mpr ⟨sub List.mem_cons_self,
          List.all_eq_true.mpr (fun y hy => decide_eq_true (first y hy))⟩,rfl⟩

theorem candidate_count (k : Nat) (names : List Nat) :
    (candidates k names).length ≤ names.length ^ k := by
  induction k with
  | zero => simp [candidates]
  | succ k ih =>
    rw [candidates,List.length_flatMap,pow_succ]
    have individual (xs : List Nat) : (extend names xs).length ≤ names.length := by
      simp only [extend,List.length_map]
      exact List.length_filter_le _ _
    have sum := List.sum_le_length_nsmul ((candidates k names).map (fun xs => (extend names xs).length))
      names.length (by intro n hn; obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hn; exact individual xs)
    exact (by simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id] using sum :
      ((candidates k names).map (fun xs => (extend names xs).length)).sum ≤
        (candidates k names).length * names.length).trans (Nat.mul_le_mul_right _ ih)

def schedule (k width : Nat) (ss : Scopes) : Option (List Nat) :=
  (candidates k (Scope.names ss)).findSome? (atInterface width ss)

theorem schedule_valid {k width : Nat} {ss : Scopes} {order : List Nat}
    (built : schedule k width ss = some order) : Schedules width ss order := by
  obtain ⟨held,_,seen⟩ := List.exists_of_findSome?_eq_some built
  exact atInterface_valid seen

theorem schedule_none {k width : Nat} {ss : Scopes} :
    schedule k width ss = none ↔
      ∀ held : List Nat, held.length = k → held ⊆ Scope.names ss → held.Pairwise (· < ·) →
        atInterface width ss held = none := by
  rw [schedule,List.findSome?_eq_none_iff]
  constructor
  · intro miss held size active sorted
    exact miss held (candidates_spec.mpr ⟨size,active,sorted⟩)
  · intro miss held h
    obtain ⟨size,active,sorted⟩ := candidates_spec.mp h
    exact miss held size active sorted

def solve (k limit width : Nat) (ts : Network) : Option Bool :=
  (schedule k width (erase ts)).bind (fun order => Order.answer limit width order ts)

theorem solve_exact {k limit width : Nat} {ts : Network} {b : Bool}
    (found : solve k limit width ts = some b) : b = true ↔ Within limit ts := by
  cases planned : schedule k width (erase ts) with
  | none => simp [solve,planned] at found
  | some order => exact Order.answer_exact (by simpa only [solve,planned,Option.bind_some] using found)

theorem solve_available (k limit width : Nat) (ts : Network) :
    (solve k limit width ts).isSome = (schedule k width (erase ts)).isSome := by
  cases h : schedule k width (erase ts) with
  | none => simp [solve,h]
  | some order =>
    obtain ⟨b,result⟩ := (schedule_valid h).answer (limit := limit) (ts := ts) rfl
    simp [solve,h,result]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface
