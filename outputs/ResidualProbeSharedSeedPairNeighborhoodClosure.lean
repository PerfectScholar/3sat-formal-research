import ResidualProbeSharedSeedPairNeighborhood

/-! Close shared-witness batches together with the existing exact rules. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact)
open Function

abbrev ValidRule (r : Edges → Option Packet) : Prop :=
  ∀ ⦃es q⦄, r es = some q → Joint.Rule es q

def step (rule : Edges → Option Packet) (q : State) : State :=
  if q.2 then q else
    match rule q.1.1 with
    | none => (q.1,true)
    | some r => ((r.1,q.1.2+r.2),false)

def run (rule : Edges → Option Packet) (es : Edges) : Packet :=
  (((step rule)^[(vertices es).length+1]) ((es,0),false)).1

private theorem step_scope {rule : Edges → Option Packet} (valid : ValidRule rule) (q : State) :
    (step rule q).1.1.length ≤ q.1.1.length ∧ vertices (step rule q).1.1 ⊆ vertices q.1.1 ∧
      (vertices (step rule q).1.1).length+(step rule q).1.2 ≤ (vertices q.1.1).length+q.1.2 := by
  cases done : q.2
  · cases h : rule q.1.1 with
    | none => simp [step,done,h]
    | some r =>
      have checked := valid h
      refine ⟨by simpa [step,done,h] using checked.edgeCount,by simpa [step,done,h] using checked.verticesIn,?_⟩
      have charge := checked.charge
      simp only [step,done,Bool.false_eq_true,ite_false,h]
      omega
  · simp [step,done]

theorem iteration_bound {rule : Edges → Option Packet} (valid : ValidRule rule) (q : State) (i : Nat) :
    ((((step rule)^[i]) q).1.1).length ≤ q.1.1.length ∧
      vertices (((step rule)^[i]) q).1.1 ⊆ vertices q.1.1 ∧
      (vertices (((step rule)^[i]) q).1.1).length+(((step rule)^[i]) q).1.2 ≤ (vertices q.1.1).length+q.1.2 := by
  induction i with
  | zero => exact ⟨le_rfl,fun _ h => h,le_rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    obtain ⟨count,names,cost⟩ := step_scope valid (((step rule)^[i]) q)
    exact ⟨count.trans ih.1,fun _ h => ih.2.1 (names h),cost.trans ih.2.2⟩

private theorem working {rule : Edges → Option Packet} (valid : ValidRule rule)
    (q : State) (active : (step rule q).2 = false) :
    q.2 = false ∧ (vertices (step rule q).1.1).length < (vertices q.1.1).length := by
  cases done : q.2
  · cases h : rule q.1.1 with
    | none => simp [step,done,h] at active
    | some r =>
      refine ⟨rfl,?_⟩
      simp only [step,done,Bool.false_eq_true,ite_false,h]
      have charge := (valid h).charge
      have positive := (valid h).positive
      omega
  · simp [step,done] at active

theorem active_bound {rule : Edges → Option Packet} (valid : ValidRule rule)
    (q : State) (i : Nat) (h : (((step rule)^[i]) q).2 = false) :
    (vertices (((step rule)^[i]) q).1.1).length+i ≤ (vertices q.1.1).length := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply'] at h ⊢
    obtain ⟨old,smaller⟩ := working valid _ h
    have bound := ih old
    omega

theorem run_stops {rule : Edges → Option Packet} (valid : ValidRule rule) (es : Edges) :
    rule (run rule es).1 = none := by
  let start : State := ((es,0),false)
  have invariant (i : Nat) : (((step rule)^[i]) start).2 = true →
      rule (((step rule)^[i]) start).1.1 = none := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      rw [iterate_succ_apply']
      let q := ((step rule)^[i]) start
      change (step rule q).2 = true → rule (step rule q).1.1 = none
      cases d : q.2
      · cases h : rule q.1.1 <;> simp [step,d,h]
      · simpa [step,d] using ih d
  have stopped : (((step rule)^[(vertices es).length+1]) start).2 = true := by
    cases h : (((step rule)^[(vertices es).length+1]) start).2
    · have impossible := active_bound valid start ((vertices es).length+1) h
      change _+((vertices es).length+1) ≤ (vertices es).length at impossible
      omega
    · rfl
  exact invariant _ stopped

theorem run_idempotent {rule : Edges → Option Packet} (valid : ValidRule rule) (es : Edges) :
    run rule (run rule es).1 = ((run rule es).1,0) := by
  let f := (run rule es).1
  have first : step rule ((f,0),false) = ((f,0),true) := by simp [step,f,run_stops valid]
  have frozen : step rule ((f,0),true) = ((f,0),true) := rfl
  unfold run
  change (((step rule)^[(vertices f).length+1]) ((f,0),false)).1 = (f,0)
  rw [iterate_succ_apply,first,iterate_fixed frozen]

private theorem step_lift {rule : Edges → Option Packet} (valid : ValidRule rule)
    {q : State} {n : Nat} (best : Exact (step rule q).1.1 n) :
    ∃ extra,(step rule q).1.2 = q.1.2+extra ∧ Exact q.1.1 (extra+n) := by
  cases done : q.2
  · cases h : rule q.1.1 with
    | none => exact ⟨0,by simp [step,done,h],by simpa [step,done,h] using best⟩
    | some r =>
      have smaller : Exact r.1 n := by simpa [step,done,h] using best
      exact ⟨r.2,by simp [step,done,h],(valid h).exactLift smaller⟩
  · exact ⟨0,by simp [step,done],by simpa [step,done] using best⟩

theorem run_exact {rule : Edges → Option Packet} (valid : ValidRule rule)
    {es : Edges} {n : Nat} (best : Exact (run rule es).1 n) :
    Exact es ((run rule es).2+n) := by
  have lift (i : Nat) (q : State) (known : Exact (((step rule)^[i]) q).1.1 n) :
      ∃ extra,(((step rule)^[i]) q).1.2 = q.1.2+extra ∧ Exact q.1.1 (extra+n) := by
    induction i generalizing q with
    | zero => exact ⟨0,by simp,by simpa using known⟩
    | succ i ih =>
      rw [iterate_succ_apply] at known ⊢
      obtain ⟨late,size,after⟩ := ih (step rule q) known
      obtain ⟨early,u,before⟩ := step_lift valid after
      exact ⟨early+late,by rw [size,u,Nat.add_assoc],by simpa only [Nat.add_assoc] using before⟩
  obtain ⟨paid,size,original⟩ := lift ((vertices es).length+1) ((es,0),false) best
  have count : (run rule es).2 = paid := by simpa [run] using size
  exact count.symm ▸ original

def simplify (es : Edges) : Option Packet := (Joint.simplify es).orElse (fun _ => extra es)

theorem simplify_valid : ValidRule simplify := by
  intro es q answer
  cases earlier : Joint.simplify es with
  | none => exact extra_rule (by simpa [simplify,earlier] using answer)
  | some r => exact Joint.simplify_rule (by simpa [simplify,earlier] using answer)

theorem simplify_none (es : Edges) : simplify es = none ↔ Joint.Settled es ∧
    ∀ u ∈ vertices es,∀ v,¬ Dominates es u v := by
  cases earlier : Joint.simplify es with
  | none =>
    have base := (Joint.simplify_none _).mp earlier
    simp [simplify,earlier,base,extra,Option.map_eq_none_iff,witness_none]
  | some r =>
    have invalid : ¬ Joint.Settled es := by
      intro h
      have collapsed := (Joint.simplify_none _).mpr h
      rw [earlier] at collapsed
      cases collapsed
    simp [simplify,earlier,invalid]

def close (es : Edges) : Packet := run simplify es

theorem close_core (es : Edges) :
    (∀ v,(v,v) ∉ (close es).1) ∧
      (∀ v ∈ vertices (close es).1,3 ≤ (Pivot.neighbors (close es).1 v).length) ∧
      (∀ u ∈ vertices (close es).1,∀ v,¬ Dominates (close es).1 u v) := by
  obtain ⟨base,no⟩ := (simplify_none _).mp (run_stops simplify_valid es)
  obtain ⟨loopless,neighbors⟩ := Joint.settled_profile base
  exact ⟨loopless,neighbors,no⟩

def minimum (es : Edges) : Option Nat :=
  let q := close es
  if q.2 = 0 then Joint.minimum es else
    ((Star.minimum q.1).map fun n => q.2+n).orElse fun _ => Joint.minimum es

theorem minimum_exact {es : Edges} {n : Nat} (result : minimum es = some n) : Exact es n := by
  by_cases empty : (close es).2 = 0
  · exact Joint.minimum_exact (by simpa [minimum,empty] using result)
  · cases h : Star.minimum (close es).1 with
    | none => exact Joint.minimum_exact (by simpa [minimum,empty,h] using result)
    | some k =>
      have eq : (close es).2+k = n := by simpa [minimum,empty,h] using result
      exact eq ▸ run_exact simplify_valid (Star.minimum_exact h)

theorem minimum_preserves {es : Edges} {n : Nat} (base : Joint.minimum es = some n) :
    minimum es = some n := by
  by_cases empty : (close es).2 = 0
  · simp [minimum,empty,base]
  · cases h : Star.minimum (close es).1 with
    | none => simp [minimum,empty,h,base]
    | some k =>
      have earlier := Joint.minimum_exact base
      have later := run_exact simplify_valid (Star.minimum_exact h)
      obtain ⟨s,_,hs,sz⟩ := earlier.1
      obtain ⟨t,_,ht,tz⟩ := later.1
      have eq : (close es).2+k = n :=
        Nat.le_antisymm (sz ▸ later.2 s hs) (tz ▸ earlier.2 t ht)
      simp [minimum,empty,h,eq]

def within (q : Input × Nat) : Option Bool :=
  let rows := normalized q.1
  let fixed := singles rows
  let rest := residual rows fixed
  if rows.any List.isEmpty then Joint.within q
  else if pairOnly rest then (minimum (edges rest)).map fun n => decide (fixed.length+n ≤ q.2)
  else none

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  dsimp only at answer
  split at answer
  · exact Joint.within_exact q answer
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

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood
