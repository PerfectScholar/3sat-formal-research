import ResidualProbeSharedSeedPairCoverEliminateScope

/-! Keep the successful scope order and replay pivots without searching for them again. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order

open Cslib.Logic.PL Cslib.Complexity Function
open CoverEliminate.Scope (Scopes erase)

def record (width : Nat) (state : Scopes × List Nat) : Scopes × List Nat :=
  match Scope.select width state.1 with
  | none => state
  | some v => (Scope.boundary state.1 v :: Scope.outside state.1 v,v :: state.2)

def trace (width rounds : Nat) (ss : Scopes) : Scopes × List Nat :=
  (record width)^[rounds] (ss,[])

def schedule (width : Nat) (ss : Scopes) : Option (List Nat) :=
  let state := trace width (Scope.names ss).length ss
  if (Scope.names state.1).isEmpty then some state.2.reverse else none

theorem record_scope (width : Nat) (state : Scopes × List Nat) :
    (record width state).1 = Scope.advance width state.1 := by
  cases h : Scope.select width state.1 <;> simp [record,Scope.advance,h]

theorem trace_scope (width rounds : Nat) (ss : Scopes) :
    (trace width rounds ss).1 = (Scope.advance width)^[rounds] ss := by
  induction rounds with
  | zero => rfl
  | succ n prior => rw [trace,iterate_succ_apply',record_scope,← trace,prior,iterate_succ_apply']

theorem schedule_ready (width : Nat) (ss : Scopes) :
    (schedule width ss).isSome = Scope.ready width ss := by
  simp only [schedule,trace_scope,Scope.ready,Scope.settle]
  cases h : (Scope.names ((Scope.advance width)^[(Scope.names ss).length] ss)).isEmpty <;>
    simp

def takePivot (limit width : Nat) (ts : Network) (v : Nat) : Option Network :=
  if (boundary ts v).length ≤ width then some (emit limit width ts v :: outside ts v) else none

def replay (limit width : Nat) (order : List Nat) (ts : Network) : Option Network :=
  order.foldl (fun state v => state.bind (fun updated => takePivot limit width updated v)) (some ts)

theorem replay_append (limit width : Nat) (a b : List Nat) (ts : Network) :
    replay limit width (a ++ b) ts = (replay limit width a ts).bind (replay limit width b) := by
  unfold replay
  rw [List.foldl_append]
  cases value : a.foldl (fun state v => state.bind (fun updated => takePivot limit width updated v)) (some ts) with
  | some t => rfl
  | none =>
    induction b with
    | nil => rfl
    | cons _ rest ih => exact ih

theorem takePivot_exact {limit width : Nat} {ts next : Network} {v : Nat}
    (h : takePivot limit width ts v = some next) : Within limit next ↔ Within limit ts := by
  unfold takePivot at h
  split at h <;> rename_i size
  · rw [← Option.some.inj h]
    exact emit_exact size
  · contradiction

theorem replay_exact {limit width : Nat} {ts completed : Network} {order : List Nat}
    (h : replay limit width order ts = some completed) : Within limit completed ↔ Within limit ts := by
  induction order generalizing ts with
  | nil =>
    obtain rfl := Option.some.inj h
    rfl
  | cons v rest ih =>
    change replay limit width ([v] ++ rest) ts = some completed at h
    rw [replay_append] at h
    change (takePivot limit width ts v).bind (replay limit width rest) = some completed at h
    cases pivot : takePivot limit width ts v with
    | none => simp [pivot] at h
    | some next =>
      have known : replay limit width rest next = some completed :=
        by simpa only [pivot,Option.bind_some] using h
      exact (ih known).trans (takePivot_exact pivot)

theorem recorded_replay (limit width rounds : Nat) (ts : Network) :
    replay limit width (trace width rounds (erase ts)).2.reverse ts =
      some ((CoverEliminate.advance limit width)^[rounds] ts) := by
  induction rounds with
  | zero => rfl
  | succ n prior =>
    let original := (CoverEliminate.advance limit width)^[n] ts
    let state := trace width n (erase ts)
    have scope : state.1 = erase original := (trace_scope ..).trans (Scope.iterate_erase limit width n ts)
    rw [trace,iterate_succ_apply',← trace,iterate_succ_apply']
    change replay limit width (record width state).2.reverse ts =
      some (CoverEliminate.advance limit width original)
    cases picked : Scope.select width state.1 with
    | none =>
      have skip : CoverEliminate.select width original = none := by rw [scope,Scope.select_erase] at picked; exact picked
      simpa only [record,picked,CoverEliminate.advance,skip,Option.elim_none] using prior
    | some v =>
      have step : CoverEliminate.select width original = some v := by rw [scope,Scope.select_erase] at picked; exact picked
      have fits := (CoverEliminate.select_some step).2
      rw [record,picked,List.reverse_cons,replay_append]
      change (replay limit width state.2.reverse ts).bind (replay limit width [v]) = _
      rw [prior]
      change takePivot limit width original v = _
      simp only [takePivot,fits,ite_true,CoverEliminate.advance,step,Option.elim_some]

def answer (limit width : Nat) (order : List Nat) (ts : Network) : Option Bool :=
  match replay limit width order ts with
  | none => none
  | some result =>
    if (CoverEliminate.names result).isEmpty then some (decide (energy result [] ≤ limit)) else none

theorem answer_exact {limit width : Nat} {order : List Nat} {ts : Network} {b : Bool}
    (found : answer limit width order ts = some b) : b = true ↔ Within limit ts := by
  cases final : replay limit width order ts with
  | none => simp [answer,final] at found
  | some result =>
    by_cases empty : (CoverEliminate.names result).isEmpty = true
    · have output : decide (energy result [] ≤ limit) = b := by simpa [answer,final,empty] using found
      rw [← output,decide_eq_true_eq,← replay_exact final]
      constructor
      · intro low
        exact ⟨[],low⟩
      · rintro ⟨a,low⟩
        have same : energy result a = energy result [] :=
          energy_congr (fun v hv => by simp [List.isEmpty_iff.mp empty] at hv)
        exact same ▸ low
    · simp [answer,final,empty] at found

theorem answer_schedule {limit width : Nat} {ts : Network} {ss : Scopes} {order : List Nat}
    (shape : erase ts = ss) (made : schedule width ss = some order) :
    answer limit width order ts = CoverEliminate.decideWithin width limit ts := by
  subst ss
  let state := trace width (Scope.names (erase ts)).length (erase ts)
  by_cases done : (Scope.names state.1).isEmpty = true
  · have eq : state.2.reverse = order := by simpa [schedule,state,done] using made
    have replayed := recorded_replay limit width (Scope.names (erase ts)).length ts
    change replay limit width state.2.reverse ts = _ at replayed
    rw [eq,Scope.names_erase] at replayed
    change replay limit width order ts = some (CoverEliminate.settle limit width ts) at replayed
    simp [answer,replayed,CoverEliminate.decideWithin]
  · simp [schedule,state,done] at made

theorem schedule_available {width : Nat} {ss : Scopes} {order : List Nat}
    (made : schedule width ss = some order) : Scope.ready width ss = true := by
  rw [← schedule_ready,made]
  rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order
