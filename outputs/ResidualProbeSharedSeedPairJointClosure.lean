import ResidualProbeSharedSeedPairDegreeTwoNative

/-! Propagate loops, retract leaves, and fold degree-two vertices in one exact descent. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff neighbors neighbors_iff)
open Function

def loopPins (es : Edges) : List Nat :=
  ((es.filter fun e => e.1 == e.2).map Prod.fst).dedup

theorem loop_pin_iff {es : Edges} {v : Nat} : v ∈ loopPins es ↔ (v,v) ∈ es := by
  simp only [loopPins,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨used,same⟩,rfl⟩
    exact (show a = b from same).symm ▸ used
  · exact fun h => ⟨(v,v),⟨h,rfl⟩,rfl⟩

private theorem loop_vertex {es : Edges} {v : Nat} (h : v ∈ loopPins es) : v ∈ vertices es :=
  vertices_iff.mpr ⟨(v,v),loop_pin_iff.mp h,Or.inl rfl⟩

theorem loop_lift {es : Edges} {n : Nat} (best : Exact (drop es (loopPins es)) n) :
    Exact es ((loopPins es).length+n) := by
  obtain ⟨⟨s,bounded,_,cover,card⟩,lower⟩ :=
    Pivot.force_exact (List.nodup_dedup _) (fun _ => loop_vertex) best
  refine ⟨⟨s,bounded,cover,card⟩,fun t covers => lower t covers ?_⟩
  intro v h
  exact (covers (v,v) (loop_pin_iff.mp (List.mem_toFinset.mp h))).elim id id

private theorem drop_vertices {es : Edges} {force : List Nat} {v : Nat}
    (used : v ∈ vertices (drop es force)) : v ∈ vertices es ∧ v ∉ force := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp used
  obtain ⟨edge,l,r⟩ := drop_iff.mp he
  exact ⟨vertices_iff.mpr ⟨e,edge,side⟩,side.elim (fun eq => eq.symm ▸ l) (fun eq => eq.symm ▸ r)⟩

private theorem vertex_charge_drop {es : Edges} {force : List Nat} (unique : force.Nodup)
    (inside : force ⊆ vertices es) :
    (vertices (drop es force)).length+force.length ≤ (vertices es).length := by
  let keep := (vertices (drop es force)).toFinset
  let pins := force.toFinset
  have separate : Disjoint keep pins :=
    Finset.disjoint_left.mpr (fun _ x pinned => (drop_vertices (List.mem_toFinset.mp x)).2 (List.mem_toFinset.mp pinned))
  have bounded : keep ∪ pins ⊆ (vertices es).toFinset :=
    Finset.union_subset (fun _ h => List.mem_toFinset.mpr (drop_vertices (List.mem_toFinset.mp h)).1)
      (fun _ h => List.mem_toFinset.mpr (inside (List.mem_toFinset.mp h)))
  have cards := Finset.card_le_card bounded
  rw [Finset.card_union_of_disjoint separate] at cards
  have vcard (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  simpa only [keep,pins,vcard,List.toFinset_card_of_nodup unique] using cards

def simplify (es : Edges) : Option Packet :=
  let pins := loopPins es
  if pins.isEmpty then
    let leaf := reduced es
    if leaf.2 = 0 then (Folding.choose es).map (fun p => (Folding.foldGraph es p,1))
    else some leaf
  else some (drop es pins,pins.length)

structure Rule (es : Edges) (q : Packet) : Prop where
  edgeCount : q.1.length ≤ es.length
  verticesIn : vertices q.1 ⊆ vertices es
  charge : (vertices q.1).length+q.2 ≤ (vertices es).length
  positive : 0 < q.2
  exactLift : ∀ {n : Nat}, Exact q.1 n → Exact es (q.2+n)

private theorem rule_drop {es : Edges} {force : List Nat} (unique : force.Nodup)
    (inside : force ⊆ vertices es) (positive : 0 < force.length)
    (lift : ∀ {n : Nat},Exact (drop es force) n → Exact es (force.length+n)) :
    Rule es (drop es force,force.length) where
  edgeCount := List.length_filter_le _ _
  verticesIn := fun _ h => (drop_vertices h).1
  charge := vertex_charge_drop unique inside
  positive := positive
  exactLift := lift

theorem simplify_rule {es : Edges} {q : Packet} (answer : simplify es = some q) : Rule es q := by
  by_cases loops : loopPins es = []
  · by_cases leaves : (hubs es).length = 0
    · cases chosen : Folding.choose es with
      | none => simp [simplify,loops,reduced,leaves,chosen] at answer
      | some p =>
        have result : (Folding.foldGraph es p,1) = q := by
          simpa [simplify,loops,reduced,leaves,chosen] using answer
        subst q
        rcases p with ⟨v,a,b⟩
        have cert : Folding.Legal es v a b := Folding.choose_valid chosen
        refine ⟨?_,?_,?_,Nat.zero_lt_succ 0,?_⟩
        · exact (List.length_map ..).le.trans (List.length_filter_le _ _)
        · intro x present
          have used := Folding.folded_vertex_subset cert (List.mem_toFinset.mpr present)
          exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase used))
        · have bound := Folding.folded_vertex_charge cert
          dsimp only
          omega
        · intro k best
          simpa only [Nat.add_comm] using Folding.fold_exact cert best
    · have result : reduced es = q := by simpa [simplify,loops,reduced,leaves] using answer
      subst q
      exact rule_drop (List.nodup_dedup _) (fun _ => hub_vertex) (Nat.zero_lt_of_ne_zero leaves) leaf_reduction
  · have empty : (loopPins es).isEmpty = false := List.isEmpty_eq_false_iff.mpr loops
    have result : (drop es (loopPins es),(loopPins es).length) = q := by
      simpa [simplify,empty] using answer
    subst q
    exact rule_drop (List.nodup_dedup _) (fun _ => loop_vertex)
      (List.length_pos_iff.mpr loops) loop_lift

def Settled (es : Edges) : Prop :=
  loopPins es = [] ∧ hubs es = [] ∧ ∀ v ∈ vertices es,Folding.mark es v = none

theorem simplify_none (es : Edges) : simplify es = none ↔ Settled es := by
  by_cases loops : loopPins es = []
  · by_cases leaves : hubs es = []
    · simp [simplify,loops,reduced,leaves,Settled,Folding.choose_none]
    · simp [simplify,loops,reduced,leaves,Settled]
  · have empty : (loopPins es).isEmpty = false := List.isEmpty_eq_false_iff.mpr loops
    simp [simplify,empty,loops,Settled]

theorem settled_profile {es : Edges} (fixed : Settled es) :
    (∀ v,(v,v) ∉ es) ∧ ∀ v ∈ vertices es,3 ≤ (neighbors es v).length := by
  have noLoop (v : Nat) : (v,v) ∉ es := by
    intro h
    have used := loop_pin_iff.mpr h
    rw [fixed.1] at used
    exact List.not_mem_nil used
  refine ⟨noLoop,fun v used => ?_⟩
  have noSelf : v ∉ neighbors es v := fun h => noLoop v ((neighbors_iff.mp h).elim id id)
  cases shape : neighbors es v with
  | nil =>
    obtain ⟨e,h,endpoint⟩ := vertices_iff.mp used
    rcases endpoint with rfl | rfl
    · have occurs := neighbors_iff.mpr (Or.inl h)
      rw [shape] at occurs
      exact (List.not_mem_nil occurs).elim
    · have occurs := neighbors_iff.mpr (Or.inr h)
      rw [shape] at occurs
      exact (List.not_mem_nil occurs).elim
  | cons a tail =>
    rw [shape] at noSelf
    have different : v ≠ a := fun eq => noSelf (by simp [eq])
    cases tail with
    | nil =>
      have yes := mate_some.mpr ⟨shape,different⟩
      rw [(Closure.hubs_empty_iff.mp fixed.2.1) v] at yes
      cases yes
    | cons b tail => cases tail with
      | nil =>
        have no : v ≠ b := fun eq => noSelf (by simp [eq])
        have distinct := Pivot.neighbors_nodup es v
        have apart : a ≠ b := by simpa [shape] using distinct
        have existsPattern := (Folding.mark_exact (p := (v,a,b))).mpr ⟨rfl,shape,apart,different,no⟩
        rw [fixed.2.2 v used] at existsPattern
        cases existsPattern
      | cons c rest => simp

def tick (q : State) : State :=
  if q.2 then q else
    match simplify q.1.1 with
    | none => (q.1,true)
    | some rest => ((rest.1,q.1.2+rest.2),false)

def close (es : Edges) : Packet :=
  ((tick^[(vertices es).length+1]) ((es,0),false)).1

private theorem tick_scope (q : State) :
    (tick q).1.1.length ≤ q.1.1.length ∧ vertices (tick q).1.1 ⊆ vertices q.1.1 ∧
      (vertices (tick q).1.1).length+(tick q).1.2 ≤ (vertices q.1.1).length+q.1.2 := by
  cases done : q.2
  · cases h : simplify q.1.1 with
    | none => simp [tick,done,h]
    | some r =>
      have checked := simplify_rule h
      refine ⟨by simpa [tick,done,h] using checked.edgeCount,by simpa [tick,done,h] using checked.verticesIn,?_⟩
      have charge := checked.charge
      simp only [tick,done,Bool.false_eq_true,ite_false,h]
      omega
  · simp [tick,done]

theorem iteration_bound (q : State) (i : Nat) :
    ((tick^[i]) q).1.1.length ≤ q.1.1.length ∧ vertices ((tick^[i]) q).1.1 ⊆ vertices q.1.1 ∧
      (vertices ((tick^[i]) q).1.1).length+((tick^[i]) q).1.2 ≤ (vertices q.1.1).length+q.1.2 := by
  induction i with
  | zero => exact ⟨le_rfl,fun _ h => h,le_rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    obtain ⟨edgesHere,verticesHere,size⟩ := tick_scope ((tick^[i]) q)
    exact ⟨edgesHere.trans ih.1,fun _ h => ih.2.1 (verticesHere h),size.trans ih.2.2⟩

private theorem working (q : State) (active : (tick q).2 = false) :
    q.2 = false ∧ (vertices (tick q).1.1).length < (vertices q.1.1).length := by
  cases done : q.2
  · cases h : simplify q.1.1 with
    | none => simp [tick,done,h] at active
    | some r =>
      have rule := simplify_rule h
      refine ⟨rfl,?_⟩
      simp only [tick,done,Bool.false_eq_true,ite_false,h]
      have charge := rule.charge
      have positive := rule.positive
      omega
  · simp [tick,done] at active

theorem active_bound (q : State) (i : Nat) (h : ((tick^[i]) q).2 = false) :
    (vertices ((tick^[i]) q).1.1).length+i ≤ (vertices q.1.1).length := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply'] at h ⊢
    obtain ⟨old,smaller⟩ := working _ h
    have bound := ih old
    omega

private theorem tick_certified (q : State) (prior : q.2 = true → Settled q.1.1) :
    (tick q).2 = true → Settled (tick q).1.1 := by
  cases done : q.2
  · cases h : simplify q.1.1 with
    | none => simpa [tick,done,h] using (simplify_none _).mp h
    | some r => simp [tick,done,h]
  · simpa [tick,done] using prior

theorem close_settled (es : Edges) : Settled (close es).1 := by
  let start : State := ((es,0),false)
  have invariant (i : Nat) : ((tick^[i]) start).2 = true → Settled ((tick^[i]) start).1.1 := by
    induction i with
    | zero => simp [start]
    | succ i ih => rw [iterate_succ_apply']; exact tick_certified _ ih
  have done : ((tick^[(vertices es).length+1]) start).2 = true := by
    cases h : ((tick^[(vertices es).length+1]) start).2
    · have no := active_bound start ((vertices es).length+1) h
      change _+((vertices es).length+1) ≤ (vertices es).length at no
      omega
    · rfl
  exact invariant _ done

theorem close_fixed {es : Edges} (fixed : Settled es) : close es = (es,0) := by
  have first : tick ((es,0),false) = ((es,0),true) := by simp [tick,(simplify_none es).mpr fixed]
  have still : tick ((es,0),true) = ((es,0),true) := rfl
  unfold close
  rw [iterate_succ_apply,first,iterate_fixed still]

theorem close_idempotent (es : Edges) : close (close es).1 = ((close es).1,0) :=
  close_fixed (close_settled es)

private theorem tick_lift {q : State} {n : Nat} (best : Exact (tick q).1.1 n) :
    ∃ extra,(tick q).1.2 = q.1.2+extra ∧ Exact q.1.1 (extra+n) := by
  cases done : q.2
  · cases h : simplify q.1.1 with
    | none => exact ⟨0,by simp [tick,done,h],by simpa [tick,done,h] using best⟩
    | some r =>
      have smaller : Exact r.1 n := by simpa [tick,done,h] using best
      exact ⟨r.2,by simp [tick,done,h],(simplify_rule h).exactLift smaller⟩
  · exact ⟨0,by simp [tick,done],by simpa [tick,done] using best⟩

theorem close_exact {es : Edges} {n : Nat} (best : Exact (close es).1 n) :
    Exact es ((close es).2+n) := by
  have lift (i : Nat) (q : State) (known : Exact ((tick^[i]) q).1.1 n) :
      ∃ extra,((tick^[i]) q).1.2 = q.1.2+extra ∧ Exact q.1.1 (extra+n) := by
    induction i generalizing q with
    | zero => exact ⟨0,by simp,by simpa using known⟩
    | succ i ih =>
      rw [iterate_succ_apply] at known ⊢
      obtain ⟨late,size,after⟩ := ih (tick q) known
      obtain ⟨early,u,before⟩ := tick_lift after
      exact ⟨early+late,by rw [size,u,Nat.add_assoc],by simpa only [Nat.add_assoc] using before⟩
  obtain ⟨paid,size,original⟩ := lift ((vertices es).length+1) ((es,0),false) best
  have count : (close es).2 = paid := by simpa [close] using size
  exact count.symm ▸ original

def minimum (es : Edges) : Option Nat :=
  let q := close es
  if q.2 = 0 then Folding.minimum es else
    ((Star.minimum q.1).map fun n => q.2+n).orElse fun _ => Folding.minimum es

theorem minimum_exact {es : Edges} {n : Nat} (result : minimum es = some n) : Exact es n := by
  by_cases empty : (close es).2 = 0
  · exact Folding.minimum_exact (by simpa [minimum,empty] using result)
  · cases h : Star.minimum (close es).1 with
    | none => exact Folding.minimum_exact (by simpa [minimum,empty,h] using result)
    | some k =>
      have eq : (close es).2+k = n := by simpa [minimum,empty,h] using result
      exact eq ▸ close_exact (Star.minimum_exact h)

theorem minimum_preserves {es : Edges} {n : Nat} (base : Folding.minimum es = some n) :
    minimum es = some n := by
  by_cases empty : (close es).2 = 0
  · simp [minimum,empty,base]
  · cases h : Star.minimum (close es).1 with
    | none => simp [minimum,empty,h,base]
    | some k =>
      have earlier := Folding.minimum_exact base
      have later := close_exact (Star.minimum_exact h)
      obtain ⟨s,_,hs,sz⟩ := earlier.1
      obtain ⟨t,_,ht,tz⟩ := later.1
      have eq := Nat.le_antisymm (sz ▸ later.2 s hs) (tz ▸ earlier.2 t ht)
      simp [minimum,empty,h,eq]

def within (q : Input × Nat) : Option Bool :=
  let rows := normalized q.1
  let fixed := singles rows
  let rest := residual rows fixed
  if rows.any List.isEmpty then Folding.within q
  else if pairOnly rest then (minimum (edges rest)).map fun n => decide (fixed.length+n ≤ q.2)
  else none

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  dsimp only at answer
  split at answer
  · exact Folding.within_exact q answer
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

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint
