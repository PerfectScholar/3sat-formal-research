import ResidualProbeSharedSeedPairLeavesNative

/-! Iterate simultaneous leaf retraction to a certified fixed point. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff neighbors neighbors_iff)
open Function

abbrev Packet := Edges × Nat
abbrev State := Packet × Bool

def advance (q : State) : State :=
  if q.2 then q else
    let next := reduced q.1.1
    ((next.1,q.1.2+next.2),next.2 == 0)

def close (es : Edges) : Packet :=
  ((advance^[es.length+1]) ((es,0),false)).1

theorem advance_sublist (q : State) : (advance q).1.1.Sublist q.1.1 := by
  cases flag : q.2
  · simp [advance,flag,reduced,drop]
  · simp [advance,flag]

private theorem reduced_strict {es : Edges} (nonempty : hubs es ≠ []) :
    (drop es (hubs es)).length < es.length := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨e,he,endp⟩ := vertices_iff.mp (hub_vertex hu)
  refine List.length_filter_lt_length_iff_exists.mpr ⟨e,he,?_⟩
  rcases endp with left | right
  · have present : e.1 ∈ hubs es := left ▸ hu
    simp [present]
  · have present : e.2 ∈ hubs es := right ▸ hu
    simp [present]

theorem step_progress (q : State) (working : (advance q).2 = false) :
    q.2 = false ∧ (advance q).1.1.length < q.1.1.length := by
  have live : q.2 = false := by
    cases flag : q.2
    · rfl
    · simp [advance,flag] at working
  have nonempty : hubs q.1.1 ≠ [] := by
    intro h
    simp [advance,live,reduced,h] at working
  exact ⟨live,by simpa [advance,live,reduced] using reduced_strict nonempty⟩

theorem iterate_sublist (q : State) (i : Nat) : ((advance^[i]) q).1.1.Sublist q.1.1 := by
  induction i with
  | zero => exact List.Sublist.refl _
  | succ i ih => rw [iterate_succ_apply']; exact (advance_sublist _).trans ih

theorem active_round_bound (q : State) (i : Nat) (working : ((advance^[i]) q).2 = false) :
    ((advance^[i]) q).1.1.length + i ≤ q.1.1.length := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply'] at working ⊢
    obtain ⟨wasWorking,decreased⟩ := step_progress _ working
    have bound := ih wasWorking
    omega

theorem advance_stable (q : State) (known : q.2 = true → hubs q.1.1 = []) :
    (advance q).2 = true → hubs (advance q).1.1 = [] := by
  cases flag : q.2
  · intro h
    have empty : hubs q.1.1 = [] := by simpa [advance,flag,reduced] using h
    simp [advance,flag,reduced,empty,drop]
  · simpa [advance,flag] using known

theorem iterate_stable (q : State) (i : Nat) (known : q.2 = true → hubs q.1.1 = []) :
    ((advance^[i]) q).2 = true → hubs ((advance^[i]) q).1.1 = [] := by
  induction i with
  | zero => exact known
  | succ j ih => rw [iterate_succ_apply']; exact advance_stable _ ih

theorem close_stable (es : Edges) : hubs (close es).1 = [] := by
  let initial : State := ((es,0),false)
  have stopped : ((advance^[es.length+1]) initial).2 = true := by
    cases flag : ((advance^[es.length+1]) initial).2
    · have bound := active_round_bound initial (es.length+1) flag
      change _ + (es.length+1) ≤ es.length at bound
      omega
    · rfl
  exact iterate_stable initial _ (by simp [initial]) stopped

theorem hubs_empty_iff {es : Edges} :
    hubs es = [] ↔ ∀ v,mate es v = none := by
  constructor
  · intro empty v
    cases h : mate es v with
    | none => rfl
    | some u =>
      obtain ⟨sole,different⟩ := mate_some.mp h
      have near : u ∈ neighbors es v := by simp [sole]
      have reverse : v ∈ neighbors es u := neighbors_iff.mpr (neighbors_iff.mp near).symm
      have vSeen : v ∈ vertices es := (List.mem_filter.mp reverse).1
      have uSeen : u ∈ vertices es := (List.mem_filter.mp near).1
      have contradictionOfOffer {a b : Nat} (seen : a ∈ vertices es) (value : offer es a = some b) : False := by
        have found := hub_iff.mpr ⟨a,seen,value⟩
        rw [empty] at found
        exact List.not_mem_nil found
      cases m : mate es u with
      | none => exact (contradictionOfOffer (b := u) vSeen (by simp [offer,h,m])).elim
      | some w =>
        have only := (mate_some.mp m).1
        rw [only] at reverse
        have eq := List.mem_singleton.mp reverse
        subst w
        rcases Nat.lt_or_gt_of_ne different with a | b
        · exact (contradictionOfOffer (b := v) uSeen (by simp [offer,m,h,a])).elim
        · exact (contradictionOfOffer (b := u) vSeen (by simp [offer,h,m,b])).elim
  · intro no
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    obtain ⟨v,_,reading⟩ := hub_iff.mp hu
    have impossible := (offer_some reading).1
    rw [no v] at impossible
    cases impossible

theorem no_leaf (g : Edges) (v : Nat) : mate (close g).1 v = none :=
  (hubs_empty_iff.mp (close_stable g)) v

private theorem iterate_frozen (q : State) (done : q.2 = true) (i : Nat) :
    (advance^[i]) q = q := by
  induction i with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih]; simp [advance,done]

theorem close_fixed {es : Edges} (stable : hubs es = []) : close es = (es,0) := by
  unfold close
  rw [iterate_succ_apply]
  have once : advance ((es,0),false) = ((es,0),true) := by simp [advance,reduced,stable,drop]
  rw [once,iterate_frozen _ rfl]

theorem close_idempotent (es : Edges) :
    close (close es).1 = ((close es).1,0) :=
  close_fixed (close_stable es)

private theorem dropped_vertices_avoid {es : Edges} {u : Nat} (present : u ∈ vertices (drop es (hubs es))) :
    u ∈ vertices es ∧ u ∉ hubs es := by
  obtain ⟨e,he,endpoint⟩ := vertices_iff.mp present
  obtain ⟨inside,left,right⟩ := drop_iff.mp he
  exact ⟨vertices_iff.mpr ⟨e,inside,endpoint⟩,endpoint.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)⟩

theorem leaf_vertex_charge (es : Edges) :
    (vertices (drop es (hubs es))).length + (hubs es).length ≤ (vertices es).length := by
  let left := (vertices (drop es (hubs es))).toFinset
  let right := (hubs es).toFinset
  have disjoint : Disjoint left right := Finset.disjoint_left.mpr
    (fun v hx hy => (dropped_vertices_avoid (List.mem_toFinset.mp hx)).2 (List.mem_toFinset.mp hy))
  have subset : left ∪ right ⊆ (vertices es).toFinset :=
    Finset.union_subset (fun _ h => List.mem_toFinset.mpr (dropped_vertices_avoid (List.mem_toFinset.mp h)).1)
      (fun _ h => List.mem_toFinset.mpr (hub_vertex (List.mem_toFinset.mp h)))
  have le := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint] at le
  change (vertices (drop es (hubs es))).toFinset.card + (hubs es).toFinset.card ≤
    (vertices es).toFinset.card at le
  have vcard (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  have hcard : (hubs es).toFinset.card = (hubs es).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  simpa only [vcard,hcard] using le

theorem advance_vertex_charge (q : State) :
    (vertices (advance q).1.1).length + (advance q).1.2 ≤ (vertices q.1.1).length + q.1.2 := by
  cases flag : q.2
  · simp only [advance,flag,Bool.false_eq_true,ite_false,reduced]
    have charge := leaf_vertex_charge q.1.1
    omega
  · simp [advance,flag]

theorem iterate_vertex_charge (q : State) (i : Nat) :
    (vertices ((advance^[i]) q).1.1).length + ((advance^[i]) q).1.2 ≤
      (vertices q.1.1).length + q.1.2 := by
  induction i with
  | zero => exact le_rfl
  | succ j ih => rw [iterate_succ_apply']; exact (advance_vertex_charge _).trans ih

theorem advance_lift {q : State} {n : Nat} (best : Exact (advance q).1.1 n) :
    ∃ changeCost, (advance q).1.2 = q.1.2+changeCost ∧ Exact q.1.1 (changeCost+n) := by
  cases flag : q.2
  · have next : Exact (drop q.1.1 (hubs q.1.1)) n := by simpa [advance,flag,reduced] using best
    exact ⟨(hubs q.1.1).length,by simp [advance,flag,reduced],leaf_reduction next⟩
  · exact ⟨0,by simp [advance,flag],by simpa [advance,flag] using best⟩

theorem iterate_lift (q : State) (i : Nat) {n : Nat} (best : Exact ((advance^[i]) q).1.1 n) :
    ∃ extra,((advance^[i]) q).1.2 = q.1.2+extra ∧ Exact q.1.1 (extra+n) := by
  induction i generalizing q with
  | zero => exact ⟨0,by simp,by simpa using best⟩
  | succ i ih =>
    rw [iterate_succ_apply] at best ⊢
    obtain ⟨later,sum,remaining⟩ := ih (advance q) best
    obtain ⟨now,equals,original⟩ := advance_lift remaining
    exact ⟨now+later,by rw [sum,equals,Nat.add_assoc],by simpa only [Nat.add_assoc] using original⟩

theorem close_lift {es : Edges} {n : Nat} (best : Exact (close es).1 n) :
    Exact es ((close es).2+n) := by
  obtain ⟨extra,size,proof⟩ := iterate_lift ((es,0),false) (es.length+1) best
  have count : (close es).2 = extra := by simpa [close] using size
  rw [count]
  exact proof

def minimum (es : Edges) : Option Nat :=
  let q := close es
  if q.2 = 0 then Leaves.minimum es
  else ((Star.minimum q.1).map fun n => q.2+n).orElse (fun _ => Leaves.minimum es)

theorem minimum_exact {es : Edges} {n : Nat} (answer : minimum es = some n) : Exact es n := by
  by_cases empty : (close es).2 = 0
  · exact Leaves.minimum_exact (by simpa [minimum,empty] using answer)
  · cases h : Star.minimum (close es).1 with
    | none => exact Leaves.minimum_exact (by simpa [minimum,empty,h] using answer)
    | some k =>
      have eq : (close es).2+k = n := by simpa [minimum,empty,h] using answer
      exact eq ▸ close_lift (Star.minimum_exact h)

theorem minimum_preserves {es : Edges} {n : Nat} (base : Leaves.minimum es = some n) :
    minimum es = some n := by
  by_cases empty : (close es).2 = 0
  · simp [minimum,empty,base]
  · cases h : Star.minimum (close es).1 with
    | none => simp [minimum,empty,h,base]
    | some k =>
      have before := Leaves.minimum_exact base
      have after := close_lift (Star.minimum_exact h)
      obtain ⟨s,_,hs,cardS⟩ := before.1
      obtain ⟨t,_,ht,cardT⟩ := after.1
      have eq := Nat.le_antisymm (cardS ▸ after.2 s hs) (cardT ▸ before.2 t ht)
      simp [minimum,empty,h,eq]

def within (q : Input × Nat) : Option Bool :=
  let rows := normalized q.1
  let fixed := singles rows
  let remaining := residual rows fixed
  if rows.any List.isEmpty then Leaves.within q
  else if pairOnly remaining then (minimum (edges remaining)).map fun n => decide (fixed.length+n ≤ q.2)
  else none

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  dsimp only at answer
  split at answer
  · exact Leaves.within_exact q answer
  · split at answer
    · rename_i shape
      cases h : minimum (edges (residual (normalized q.1) (singles (normalized q.1)))) with
      | none => simp [h] at answer
      | some n =>
        simp only [h,Option.map_some,Option.some.injEq] at answer
        rw [← answer,decide_eq_true_eq,optimum_grouped (Components.optimum_of_exact shape (minimum_exact h))]
    · contradiction

def attempt (q : Instance × Input) : Option Bool :=
  if q.1 == grouped q.2.1 q.2.2 q.1.2.2 then within (q.2,q.1.2.2) else none

theorem attempt_exact (q : Instance × Input) {b : Bool} (answer : attempt q = some b) :
    b = true ↔ q.1 ∈ SmallRefutation := by
  unfold attempt at answer
  split at answer
  · rename_i eq
    exact (within_exact _ answer).trans
      (Iff.of_eq (congrArg (fun x => x ∈ SmallRefutation) (beq_iff_eq.mp eq).symm))
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure
