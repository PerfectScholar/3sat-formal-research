import ResidualProbeSharedSeedPairDegreeTwo

/-! Discover and fold degree-two vertices to a fixed point before calling the residual solver. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop)
open Function

def findCenter (es : Edges) : Option Nat :=
  (vertices es).find? fun v => (mark es v).isSome

def choose (es : Edges) : Option Pattern := (findCenter es).bind (mark es)

theorem choose_valid {es : Edges} {p : Pattern} (result : choose es = some p) :
    Legal es p.1 p.2.1 p.2.2 := by
  cases h : findCenter es with
  | none => simp [choose,h] at result
  | some v =>
    have marked : mark es v = some p := by simpa [choose,h] using result
    exact (mark_exact.mp marked).2

theorem choose_none (es : Edges) : choose es = none ↔ ∀ v ∈ vertices es,mark es v = none := by
  cases result : findCenter es with
  | none =>
    have all := List.find?_eq_none.mp result
    refine ⟨fun _ u seen => ?_,fun _ => by simp [choose,result]⟩
    have cannot := all u seen
    cases hit : mark es u with
    | none => rfl
    | some p => simp [hit] at cannot
  | some u =>
    have present : u ∈ vertices es := List.mem_of_find?_eq_some result
    have positive : (mark es u).isSome = true :=
      List.find?_some (p := fun v => (mark es v).isSome) result
    cases h : mark es u with
    | none => simp [h] at positive
    | some p =>
      refine ⟨fun no => ?_,fun all => ?_⟩
      · simp [choose,result,h] at no
      · have no := all u present
        rw [h] at no
        cases no

def tick (q : State) : State :=
  if q.2 then q else
    match choose q.1.1 with
    | none => (q.1,true)
    | some p => ((foldGraph q.1.1 p,q.1.2+1),false)

def fuel (es : Edges) : Nat := (vertices es).length/2+1

def saturate (es : Edges) : Packet := ((tick^[fuel es]) ((es,0),false)).1

private theorem fold_edge_length (es : Edges) (p : Pattern) :
    (foldGraph es p).length ≤ es.length := by
  simpa [foldGraph,drop] using List.length_filter_le
    (fun e => !([p.1].contains e.1 || [p.1].contains e.2)) es

theorem tick_edge_length (q : State) : (tick q).1.1.length ≤ q.1.1.length := by
  cases done : q.2
  · cases h : choose q.1.1 with
    | none => simp [tick,done,h]
    | some p => simpa [tick,done,h] using fold_edge_length q.1.1 p
  · simp [tick,done]

theorem tick_vertices (q : State) : vertices (tick q).1.1 ⊆ vertices q.1.1 := by
  cases done : q.2
  · cases h : choose q.1.1 with
    | none => simp [tick,done,h]
    | some p =>
      rcases p with ⟨v,a,b⟩
      intro u used
      have here : u ∈ vertices (foldGraph q.1.1 (v,a,b)) := by simpa [tick,done,h] using used
      have keep := folded_vertex_subset (choose_valid h) (List.mem_toFinset.mpr here)
      exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase keep))
  · simp [tick,done]

theorem tick_charge (q : State) :
    (vertices (tick q).1.1).length+2*(tick q).1.2 ≤ (vertices q.1.1).length+2*q.1.2 := by
  cases done : q.2
  · cases h : choose q.1.1 with
    | none => simp [tick,done,h]
    | some p =>
      rcases p with ⟨v,a,b⟩
      simp only [tick,done,Bool.false_eq_true,ite_false,h]
      have shrink : (vertices (foldGraph q.1.1 (v,a,b))).length+2 ≤ (vertices q.1.1).length :=
        folded_vertex_charge (choose_valid h)
      omega
  · simp [tick,done]

private theorem tick_progress (q : State) (active : (tick q).2 = false) :
    q.2 = false ∧ (vertices (tick q).1.1).length+2 ≤ (vertices q.1.1).length := by
  cases done : q.2
  · cases h : choose q.1.1 with
    | none => simp [tick,done,h] at active
    | some p =>
      rcases p with ⟨v,a,b⟩
      exact ⟨rfl,by simpa [tick,done,h] using folded_vertex_charge (choose_valid h)⟩
  · simp [tick,done] at active

theorem iteration_bound (q : State) (i : Nat) :
    ((tick^[i]) q).1.1.length ≤ q.1.1.length ∧
    vertices ((tick^[i]) q).1.1 ⊆ vertices q.1.1 ∧
    (vertices ((tick^[i]) q).1.1).length+2*((tick^[i]) q).1.2 ≤ (vertices q.1.1).length+2*q.1.2 := by
  induction i with
  | zero => exact ⟨le_rfl,fun _ h => h,le_rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ⟨(tick_edge_length _).trans ih.1,fun _ h => ih.2.1 (tick_vertices _ h),
      (tick_charge _).trans ih.2.2⟩

theorem active_bound (q : State) (i : Nat) (h : ((tick^[i]) q).2 = false) :
    (vertices ((tick^[i]) q).1.1).length+2*i ≤ (vertices q.1.1).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply'] at h ⊢
    obtain ⟨before,decrease⟩ := tick_progress _ h
    have upper := ih before
    omega

private theorem tick_certified (q : State) (prior : q.2 = true → choose q.1.1 = none) :
    (tick q).2 = true → choose (tick q).1.1 = none := by
  cases done : q.2
  · cases h : choose q.1.1 with
    | none => simp [tick,done,h]
    | some p => simp [tick,done,h]
  · simpa [tick,done] using prior

theorem at_fixed_point (es : Edges) : ∀ v ∈ vertices (saturate es).1,mark (saturate es).1 v = none := by
  let orig : State := ((es,0),false)
  have results (i : Nat) : ((tick^[i]) orig).2 = true → choose ((tick^[i]) orig).1.1 = none := by
    induction i with
    | zero => simp [orig]
    | succ i ih => rw [iterate_succ_apply']; exact tick_certified _ ih
  have finished : ((tick^[fuel es]) orig).2 = true := by
    cases h : ((tick^[fuel es]) orig).2
    · have bound := active_bound orig (fuel es) h
      change _+2*((vertices es).length/2+1) ≤ (vertices es).length at bound
      omega
    · rfl
  exact (choose_none _).mp (results (fuel es) finished)

private theorem tick_lift {q : State} {n : Nat} (best : Exact (tick q).1.1 n) :
    ∃ extra,(tick q).1.2 = q.1.2+extra ∧ Exact q.1.1 (extra+n) := by
  cases done : q.2
  · cases h : choose q.1.1 with
    | none => exact ⟨0,by simp [tick,done,h],by simpa [tick,done,h] using best⟩
    | some p =>
      rcases p with ⟨v,a,b⟩
      have residualBest : Exact (foldGraph q.1.1 (v,a,b)) n := by simpa [tick,done,h] using best
      exact ⟨1,by simp [tick,done,h],by simpa only [Nat.add_comm] using fold_exact (choose_valid h) residualBest⟩
  · exact ⟨0,by simp [tick,done],by simpa [tick,done] using best⟩

theorem saturate_exact {es : Edges} {n : Nat} (best : Exact (saturate es).1 n) :
    Exact es ((saturate es).2+n) := by
  have lift (i : Nat) (q : State) (known : Exact ((tick^[i]) q).1.1 n) :
      ∃ extra,((tick^[i]) q).1.2 = q.1.2+extra ∧ Exact q.1.1 (extra+n) := by
    induction i generalizing q with
    | zero => exact ⟨0,by simp,by simpa using known⟩
    | succ i ih =>
      rw [iterate_succ_apply] at known ⊢
      obtain ⟨late,size,after⟩ := ih (tick q) known
      obtain ⟨early,u,before⟩ := tick_lift after
      exact ⟨early+late,by rw [size,u,Nat.add_assoc],by simpa only [Nat.add_assoc] using before⟩
  obtain ⟨paid,size,original⟩ := lift (fuel es) ((es,0),false) best
  have count : (saturate es).2 = paid := by simpa [saturate] using size
  exact count.symm ▸ original

def prepared (es : Edges) : Packet :=
  let before := Closure.close es
  let after := saturate before.1
  (after.1,before.2+after.2)

theorem prepared_exact {es : Edges} {n : Nat} (best : Exact (prepared es).1 n) :
    Exact es ((prepared es).2+n) := by
  simpa only [prepared,Nat.add_assoc] using close_lift (saturate_exact best)

def minimum (es : Edges) : Option Nat :=
  let q := prepared es
  if q.2 = 0 then Closure.minimum es else
    ((Closure.minimum q.1).map fun n => q.2+n).orElse fun _ => Closure.minimum es

theorem minimum_exact {es : Edges} {n : Nat} (result : minimum es = some n) : Exact es n := by
  by_cases empty : (prepared es).2 = 0
  · exact Closure.minimum_exact (by simpa [minimum,empty] using result)
  · cases h : Closure.minimum (prepared es).1 with
    | none => exact Closure.minimum_exact (by simpa [minimum,empty,h] using result)
    | some k =>
      have eq : (prepared es).2+k = n := by simpa [minimum,empty,h] using result
      exact eq ▸ prepared_exact (Closure.minimum_exact h)

theorem minimum_preserves {es : Edges} {n : Nat} (base : Closure.minimum es = some n) :
    minimum es = some n := by
  by_cases empty : (prepared es).2 = 0
  · simp [minimum,empty,base]
  · cases h : Closure.minimum (prepared es).1 with
    | none => simp [minimum,empty,h,base]
    | some k =>
      have earlier := Closure.minimum_exact base
      have later := prepared_exact (Closure.minimum_exact h)
      obtain ⟨s,_,hs,sz⟩ := earlier.1
      obtain ⟨t,_,ht,tz⟩ := later.1
      have eq := Nat.le_antisymm (sz ▸ later.2 s hs) (tz ▸ earlier.2 t ht)
      simp [minimum,empty,h,eq]

def within (q : Input × Nat) : Option Bool :=
  let rows := normalized q.1
  let fixed := singles rows
  let rest := residual rows fixed
  if rows.any List.isEmpty then Closure.within q
  else if pairOnly rest then (minimum (edges rest)).map fun n => decide (fixed.length+n ≤ q.2)
  else none

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  dsimp only at answer
  split at answer
  · exact Closure.within_exact q answer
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

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding
