import ResidualChoiceFrontierCutRoute

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue

open Finset Relation

private abbrev Member {n : Nat} (allowed : Finset (Cut n)) := {s : Cut n // s ∈ allowed}

private def candidate {n : Nat} {allowed : Finset (Cut n)} (known : Finset (Member allowed))
    (q : Member allowed) (i : Fin n) : Option (Member allowed × Fin n) :=
  if i ∈ q.val then
    if listed : q.val.erase i ∈ allowed then
      let p : Member allowed := ⟨q.val.erase i,listed⟩
      if p ∈ known then some (p,i) else none
    else none
  else none

private def predecessor {n : Nat} {allowed : Finset (Cut n)} (known : Finset (Member allowed))
    (q : Member allowed) : Option (Member allowed × Fin n) :=
  (List.finRange n).findSome? (candidate known q)

private theorem predecessor_sound {n : Nat} {h : Scopes n} {cap : Nat} {known : Finset (Node h cap)}
    {q p : Node h cap} {i : Fin n} (hit : predecessor known q = some (p,i)) :
    p ∈ known ∧ i ∉ p.val ∧ q.val = insert i p.val := by
  obtain ⟨j,_,found⟩ := List.exists_of_findSome?_eq_some hit
  unfold candidate at found
  split at found
  · rename_i used
    split at found
    · rename_i listed
      dsimp only at found
      split at found
      · rename_i seen
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
        exact ⟨seen,notMem_erase _ _,(insert_erase used).symm⟩
      · contradiction
    · contradiction
  · contradiction

private theorem predecessor_complete {n : Nat} {h : Scopes n} {cap : Nat} {known : Finset (Node h cap)}
    {q p : Node h cap} (hp : p ∈ known) (edge : AddEdge p q) :
    ∃ result, predecessor known q = some result := by
  obtain ⟨i,fresh,shape⟩ := edge
  have used : i ∈ q.val := shape.symm ▸ mem_insert_self _ _
  have same : q.val.erase i = p.val := by rw [shape,erase_insert fresh]
  have found : candidate known q i = some (p,i) := by
    simp [candidate,used,same,p.property,hp]
  cases status : predecessor known q with
  | some x => exact ⟨x,rfl⟩
  | none =>
    have nope := List.findSome?_eq_none_iff.mp status i (List.mem_finRange i)
    rw [found] at nope
    contradiction

def unwind {n : Nat} {allowed : Finset (Cut n)} (known : Finset (Member allowed)) :
    Nat → Member allowed → List (Fin n) → Option (List (Fin n))
  | 0,q,tail => if q.val = ∅ then some tail else none
  | k+1,q,tail => if q.val = ∅ then some tail else
      (predecessor known q).bind fun (p,i) => unwind known k p (i::tail)

/-- Charge the entire list of possible deleted indices on every unwind round. -/
def unwindProbes {n : Nat} {allowed : Finset (Cut n)} (known : Finset (Member allowed)) :
    Nat → Member allowed → Nat
  | 0,_ => 0
  | k+1,q => if q.val = ∅ then 0 else
      n + (predecessor known q).elim 0 (fun p => unwindProbes known k p.1)

theorem unwindProbes_bound {n : Nat} {allowed : Finset (Cut n)} (known : Finset (Member allowed))
    (fuel : Nat) (q : Member allowed) : unwindProbes known fuel q ≤ fuel*n := by
  induction fuel generalizing q with
  | zero => simp [unwindProbes]
  | succ fuel ih =>
    by_cases empty : q.val = ∅
    · simp [unwindProbes,empty]
    · have bound : (predecessor known q).elim 0 (fun p => unwindProbes known fuel p.1) ≤ fuel*n := by
        cases found : predecessor known q with
        | none => simp
        | some p => exact ih p.1
      simpa only [unwindProbes,empty,ite_false,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add_left bound n

theorem unwind_sound {n : Nat} {h : Scopes n} {cap fuel : Nat} {known : Finset (Node h cap)}
    {q : Node h cap} {tail order : List (Fin n)} (suffix : Route h cap q.val tail)
    (hit : unwind known fuel q tail = some order) : Route h cap ∅ order := by
  induction fuel generalizing q tail with
  | zero =>
    by_cases empty : q.val = ∅
    · have eq : tail = order := by simpa [unwind,empty] using hit
      exact empty ▸ eq ▸ suffix
    · simp [unwind,empty] at hit
  | succ fuel ih =>
    by_cases empty : q.val = ∅
    · have eq : tail = order := by simpa [unwind,empty] using hit
      exact empty ▸ eq ▸ suffix
    · have found : (predecessor known q).bind (fun (p,i) => unwind known fuel p (i::tail)) = some order :=
        by simpa [unwind,empty] using hit
      obtain ⟨⟨p,i⟩,prior,run⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨_,fresh,eq⟩ := predecessor_sound prior
      have fit : (boundary h (insert i p.val)).card ≤ cap := eq ▸ catalogue_sound q.property
      exact ih (.push fresh fit (eq ▸ suffix)) run

theorem unwind_complete {n : Nat} {h : Scopes n} {cap fuel : Nat} {q : Node h cap} {tail : List (Fin n)}
    (hit : q ∈ reachable h cap) (enough : q.val.card ≤ fuel) :
    ∃ order, unwind (reachable h cap) fuel q tail = some order := by
  induction fuel generalizing q tail with
  | zero =>
    have empty : q.val = ∅ := card_eq_zero.mp (by omega)
    exact ⟨tail,by simp [unwind,empty]⟩
  | succ fuel ih =>
    by_cases empty : q.val = ∅
    · exact ⟨tail,by simp [unwind,empty]⟩
    · have someBefore : ∃ p, predecessor (reachable h cap) q = some p := by
        rcases (mem_reachable.mp hit).cases_tail with same | ⟨p,path,edge⟩
        · exact (empty (congrArg Subtype.val same)).elim
        · exact predecessor_complete (mem_reachable.mpr path) edge
      obtain ⟨⟨p,i⟩,before⟩ := someBefore
      obtain ⟨seen,fresh,eq⟩ := predecessor_sound before
      have decrease : q.val.card = p.val.card+1 := by rw [eq,card_insert_of_notMem fresh]
      obtain ⟨order,found⟩ := ih (tail := i::tail) seen (by omega)
      exact ⟨order,by simp [unwind,empty,before,found]⟩

def findOrder {n : Nat} (h : Scopes n) (cap : Nat) : Option (List (Fin n)) :=
  let allowed := catalogue h cap
  let known := reachable h cap
  let goal := finish h cap
  if goal ∈ known then unwind (allowed := allowed) known n goal [] else none

theorem findOrder_sound {n : Nat} {h : Scopes n} {cap : Nat} {ord : List (Fin n)}
    (hit : findOrder h cap = some ord) : Route h cap ∅ ord := by
  by_cases good : finish h cap ∈ reachable h cap
  · exact unwind_sound Route.done (by simpa [findOrder,good] using hit)
  · simp [findOrder,good] at hit

theorem findOrder_iff {n : Nat} (h : Scopes n) (cap : Nat) :
    (∃ ord, findOrder h cap = some ord) ↔ search h cap = true := by
  constructor
  · rintro ⟨ord,hit⟩
    by_contra bad
    have absent : finish h cap ∉ reachable h cap := by simpa [search] using bad
    simp [findOrder,absent] at hit
  · intro yes
    have atGoal : finish h cap ∈ reachable h cap := of_decide_eq_true yes
    obtain ⟨ord,found⟩ := unwind_complete (fuel := n) (tail := []) atGoal (by simp [finish])
    exact ⟨ord,by simpa [findOrder,atGoal] using found⟩

def decideWithCatalogue (cap : Nat) (ts : Network) : Option Bool :=
  (findOrder (asScopes ts) cap).bind fun ord => decideTables cap (ord.map ts.get)

theorem decideWithCatalogue_exact {cap : Nat} {ts : Network} {verdict : Bool}
    (hit : decideWithCatalogue cap ts = some verdict) : verdict = true ↔ Sat ts := by
  obtain ⟨ord,chosen,solved⟩ := Option.bind_eq_some_iff.mp hit
  have perm := route_permutation (findOrder_sound chosen)
  rw [decideTables_exact solved]
  constructor <;> rintro ⟨a,good⟩ <;> refine ⟨a,?_⟩
  · exact fun t ht => good t (perm.mem_iff.mpr ht)
  · exact fun t ht => good t (perm.mem_iff.mp ht)

theorem decideWithCatalogue_total {cap : Nat} {ts : Network} (connected : Connected (asScopes ts))
    (rank : Order.RankThree ts) :
    (∃ verdict, decideWithCatalogue cap ts = some verdict) ↔ Order.Feasible cap ([],ts) := by
  rw [← search_iff_feasible connected,← findOrder_iff]
  constructor
  · rintro ⟨verdict,hit⟩
    obtain ⟨ord,chosen,_⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨ord,chosen⟩
  · rintro ⟨ord,chosen⟩
    have r := findOrder_sound chosen
    have perm := route_permutation r
    have rankNew : Order.RankThree (ord.map ts.get) := fun t ht => rank t (perm.mem_iff.mp ht)
    obtain ⟨verdict,hit⟩ := (Order.decidable_order_iff rankNew).mpr (route_narrow (done := []) r rfl)
    exact ⟨verdict,by simp [decideWithCatalogue,chosen,hit]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue
