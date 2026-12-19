import ResidualChoiceFrontierCutCatalogue
import Mathlib.Data.List.Perm.Basic

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue

open Finset Relation

abbrev Node {n : Nat} (h : Scopes n) (cap : Nat) := {s : Cut n // s ∈ catalogue h cap}

def start {n : Nat} (h : Scopes n) (cap : Nat) : Node h cap :=
  ⟨∅,mem_insert_self _ _⟩

def finish {n : Nat} (h : Scopes n) (cap : Nat) : Node h cap :=
  ⟨univ,mem_insert_of_mem (mem_insert_self _ _)⟩

def AddEdge {n : Nat} {h : Scopes n} {cap : Nat} (a b : Node h cap) : Prop :=
  ∃ i : Fin n, i ∉ a.val ∧ b.val = insert i a.val

instance {n : Nat} (h : Scopes n) (cap : Nat) : DecidableRel (AddEdge (h := h) (cap := cap)) :=
  fun a b => inferInstanceAs (Decidable (∃ i : Fin n, i ∉ a.val ∧ b.val = insert i a.val))

def reachable {n : Nat} (h : Scopes n) (cap : Nat) : Finset (Node h cap) :=
  close AddEdge {start h cap}

theorem mem_reachable {n : Nat} {h : Scopes n} {cap : Nat} {a : Node h cap} :
    a ∈ reachable h cap ↔ ReflTransGen AddEdge (start h cap) a := by
  simp [reachable,mem_close]

def search {n : Nat} (h : Scopes n) (cap : Nat) : Bool := decide (finish h cap ∈ reachable h cap)

inductive Route {n : Nat} (h : Scopes n) (cap : Nat) : Cut n → List (Fin n) → Prop
  | done : Route h cap univ []
  | push {s : Cut n} {i : Fin n} {rest : List (Fin n)} :
      i ∉ s → (boundary h (insert i s)).card ≤ cap →
      Route h cap (insert i s) rest → Route h cap s (i::rest)

private theorem from_path {n : Nat} {h : Scopes n} {cap : Nat} {a : Node h cap}
    (p : ReflTransGen AddEdge a (finish h cap)) : ∃ order, Route h cap a.val order := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.done⟩
  | @head a b edge rest ih =>
    obtain ⟨i,fresh,shape⟩ := edge
    obtain ⟨tail,route⟩ := ih
    have small := catalogue_sound b.property
    rw [shape] at small route
    exact ⟨i::tail,.push fresh small route⟩

private theorem to_path {n : Nat} {h : Scopes n} {cap : Nat} (connected : Connected h)
    {s : Cut n} {order : List (Fin n)} (route : Route h cap s order)
    (listed : s ∈ catalogue h cap) :
    ReflTransGen AddEdge (⟨s,listed⟩ : Node h cap) (finish h cap) := by
  induction route with
  | done => exact .refl
  | @push s i rest fresh small onward ih =>
    have inside : insert i s ∈ catalogue h cap := catalogue_complete connected small
    exact (ih inside).head ⟨i,fresh,rfl⟩

theorem search_iff_route {n : Nat} {h : Scopes n} (connected : Connected h) (cap : Nat) :
    search h cap = true ↔ ∃ order, Route h cap ∅ order := by
  have existsPath : search h cap = true ↔ ReflTransGen AddEdge (start h cap) (finish h cap) := by
    simpa only [search,decide_eq_true_eq] using (mem_reachable (a := finish h cap))
  exact existsPath.trans ⟨from_path,fun ⟨_,r⟩ => to_path connected r (start h cap).property⟩

theorem Route.remainder {n : Nat} {h : Scopes n} {cap : Nat} {s : Cut n} {order : List (Fin n)}
    (route : Route h cap s order) : order.toFinset = sᶜ ∧ order.Nodup := by
  induction route with
  | done => simp
  | @push s i rest fresh small onward ih =>
    have absent : i ∉ rest := by
      intro seen
      have use : i ∈ rest.toFinset := List.mem_toFinset.mpr seen
      rw [ih.1] at use
      exact (mem_compl.mp use) (mem_insert_self _ _)
    refine ⟨?_,List.nodup_cons.mpr ⟨absent,ih.2⟩⟩
    rw [List.toFinset_cons,ih.1]
    ext j
    simp only [mem_insert,mem_compl]
    by_cases same : j = i
    · subst j
      simp [fresh]
    · simp [same]

def asScopes (ts : Network) : Scopes ts.length := fun i => (ts.get i).1.toFinset

private theorem uses_names {ts : Network} (part : List (Fin ts.length)) (v : Nat) :
    v ∈ uses (asScopes ts) part.toFinset ↔ v ∈ names (part.map ts.get) := by
  simp only [uses,mem_biUnion,List.mem_toFinset,asScopes,mem_names,List.mem_map]
  aesop

private theorem width_iff {ts : Network} {done waiting : List (Fin ts.length)} {cap : Nat}
    (cover : waiting.toFinset = done.toFinsetᶜ) :
    Order.Width cap (done.map ts.get,waiting.map ts.get) ↔
      (boundary (asScopes ts) done.toFinset).card ≤ cap := by
  have same : (Order.live (done.map ts.get) (waiting.map ts.get)).toFinset =
      boundary (asScopes ts) done.toFinset := by
    ext v
    simp only [List.mem_toFinset,Order.mem_live,boundary,mem_inter,← cover,uses_names]
  have noDup : (Order.live (done.map ts.get) (waiting.map ts.get)).Nodup := (List.nodup_dedup _).filter _
  change (Order.live (done.map ts.get) (waiting.map ts.get)).length ≤ cap ↔ _
  rw [← same,List.toFinset_card_of_nodup noDup]

theorem route_narrow {ts : Network} {cap : Nat} {s : Cut ts.length} {order done : List (Fin ts.length)}
    (r : Route (asScopes ts) cap s order) (rep : done.toFinset = s) :
    Order.Narrow cap (done.map ts.get) (order.map ts.get) := by
  induction r generalizing done with
  | done => exact .nil _
  | @push s i rest fresh small onward ih =>
    have mark : (i::done).toFinset = insert i s := by simp [rep]
    have cover : rest.toFinset = (i::done).toFinsetᶜ := onward.remainder.1.trans (by rw [mark])
    have smallHere : (boundary (asScopes ts) (i::done).toFinset).card ≤ cap := mark.symm ▸ small
    exact .cons ((width_iff cover).mpr smallHere) (ih mark)

private theorem append_cover {n : Nat} {done rest : List (Fin n)}
    (perm : (done++rest).Perm (List.finRange n)) : rest.toFinset = done.toFinsetᶜ := by
  have distinct : (done++rest).Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
  have apart := (List.nodup_append.mp distinct).2.2
  ext i
  simp only [List.mem_toFinset,mem_compl]
  constructor
  · intro waiting past
    exact apart i past i waiting rfl
  · intro missing
    have used : i ∈ done++rest := perm.mem_iff.mpr (List.mem_finRange i)
    exact (List.mem_append.mp used).resolve_left missing

theorem narrow_route {ts : Network} {cap : Nat} {done order : List (Fin ts.length)}
    (perm : (done++order).Perm (List.finRange ts.length))
    (r : Order.Narrow cap (done.map ts.get) (order.map ts.get)) :
    Route (asScopes ts) cap done.toFinset order := by
  induction order generalizing done with
  | nil =>
    have cover := append_cover perm
    have every : done.toFinset = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra missing
      have h : i ∈ ([] : List (Fin ts.length)).toFinset := cover.symm ▸ mem_compl.mpr missing
      simp at h
    rw [every]
    exact .done
  | cons i rest ih =>
    cases r with
    | cons fit onward =>
      have mark : ((i::done)++rest).Perm (List.finRange ts.length) :=
        List.perm_middle.symm.trans perm
      have cover := append_cover mark
      have small := (width_iff (ts := ts) (cap := cap) cover).mp fit
      have fresh : i ∉ done.toFinset := by
        have all : (done++i::rest).Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
        exact fun h => (List.nodup_append.mp all).2.2 i (List.mem_toFinset.mp h) i List.mem_cons_self rfl
      have later := ih mark onward
      exact .push fresh (by simpa using small) (by simpa using later)

private theorem map_input (ts : Network) : (List.finRange ts.length).map ts.get = ts := by
  rw [← List.ofFn_eq_map,List.ofFn_get]

theorem route_permutation {ts : Network} {cap : Nat} {ids : List (Fin ts.length)}
    (r : Route (asScopes ts) cap ∅ ids) : (ids.map ts.get).Perm ts := by
  have cover : ids.toFinset = univ := by simpa using r.remainder.1
  have same : ids.Perm (List.finRange ts.length) := by
    apply (List.perm_ext_iff_of_nodup r.remainder.2 (List.nodup_finRange _)).mpr
    intro i
    exact ⟨fun _ => List.mem_finRange i,fun _ => List.mem_toFinset.mp (cover.symm ▸ mem_univ _)⟩
  simpa only [map_input] using same.map ts.get

theorem search_iff_feasible {ts : Network} (connected : Connected (asScopes ts)) (cap : Nat) :
    search (asScopes ts) cap = true ↔ Order.Feasible cap ([],ts) := by
  rw [search_iff_route connected]
  constructor
  · rintro ⟨ids,r⟩
    exact ⟨ids.map ts.get,route_permutation r,route_narrow (done := []) r rfl⟩
  · rintro ⟨order,perm,valid⟩
    have ordered : order.Perm ((List.finRange ts.length).map ts.get) := by simpa [map_input] using perm
    have lift := congrFun (congrFun (List.eq_map_comp_perm ts.get).symm order) (List.finRange ts.length)
    obtain ⟨ids,shape,all⟩ := lift.mp ordered
    exact ⟨ids,narrow_route (done := []) all (shape ▸ valid)⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue
