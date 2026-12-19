import ResidualAffineObservationRankSharedVisits

/-! A bounded sequence of explicit stack steps implements the shared recursion. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineClauseVolume (Query)

set_option maxHeartbeats 2450000
set_option maxRecDepth 14500

abbrev Task := (Nat × Query) ⊕ Menus
abbrev State := List Task × List (Option Bool)

def tick (k cap : Nat) : State → State
  | ([],done) => ([],done)
  | (.inl (0,q)::todo,done) => (todo,Conditioned.solve k cap q :: done)
  | (.inl (fuel+1,q)::todo,done) =>
    match Conditioned.solve k cap q with
    | some b => (todo,some b::done)
    | none =>
      match choose k q with
      | none => (todo,none::done)
      | some plan => ((keys plan.2).map (fun p => .inl (fuel,p)) ++ (.inr plan.2::todo),done)
  | (.inr ms::todo,done) =>
    let qs := keys ms
    let received := (done.take qs.length).reverse
    (todo,collectRows (qs.zip received) ms :: done.drop qs.length)

def run (k cap : Nat) : Nat → State → State
  | 0,s => s
  | n+1,s => run k cap n (tick k cap s)

theorem run_add (k cap a b : Nat) (s : State) :
    run k cap (a+b) s = run k cap b (run k cap a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add,run] using ih (tick k cap s)

theorem run_idle (k cap n : Nat) (done : List (Option Bool)) : run k cap n ([],done) = ([],done) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def steps (k cap : Nat) : Nat → Query → Nat
  | 0,_ => 1
  | n+1,q =>
    if (Conditioned.solve k cap q).isSome then 1 else
      match choose k q with
      | none => 1
      | some plan => ((keys plan.2).map (steps k cap n)).sum + 1 + 1

private theorem zip_answers (answer : Query → Option Bool) (qs : List Query) :
    qs.zip (qs.map answer) = qs.map (fun q => (q,answer q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons,List.zip_cons_cons,ih]

private theorem finish_tick (k cap fuel : Nat) (ms : Menus) (todo : List Task) (done : List (Option Bool)) :
    tick k cap (.inr ms::todo,((keys ms).map (solveFuel k cap fuel)).reverse ++ done) =
      (todo,evaluate (solveFuel k cap fuel) ms :: done) := by
  let qs := keys ms
  let answers := (qs.map (solveFuel k cap fuel)).reverse
  have size : answers.length = qs.length := by simp [answers]
  have take : (answers ++ done).take qs.length = answers := by rw [← size]; simp
  have drop : (answers ++ done).drop qs.length = done := by rw [← size]; simp
  change (todo,collectRows (qs.zip ((answers ++ done).take qs.length).reverse) ms ::
    (answers ++ done).drop qs.length) = _
  rw [take,drop]
  simp only [answers,List.reverse_reverse,zip_answers,qs,table,evaluate]

/-- Executing a visit returns its recursive answer and leaves the continuation untouched. -/
theorem run_visit (k cap fuel : Nat) (q : Query) (todo : List Task) (done : List (Option Bool)) :
    run k cap (steps k cap fuel q) (.inl (fuel,q)::todo,done) =
      (todo,solveFuel k cap fuel q::done) := by
  induction fuel generalizing q todo done with
  | zero => rfl
  | succ fuel ih =>
    cases base : Conditioned.solve k cap q with
    | some b => simp [steps,base,run,tick,solveFuel]
    | none =>
      cases selected : choose k q with
      | none => simp [steps,base,selected,run,tick,solveFuel]
      | some plan =>
        have all (ps : List Query) (later : List Task) (replies : List (Option Bool)) :
            run k cap ((ps.map (steps k cap fuel)).sum) ((ps.map (fun p => .inl (fuel,p))) ++ later,replies) =
              (later,(ps.map (solveFuel k cap fuel)).reverse ++ replies) := by
          induction ps generalizing replies with
          | nil => rfl
          | cons x xs tail =>
            simp only [List.map_cons,List.sum_cons,List.cons_append,List.reverse_cons,List.append_assoc,
              List.nil_append]
            rw [run_add,ih,tail]
        simp only [steps,base,Option.isSome_none,Bool.false_eq_true,ite_false,selected,solveFuel,
          Option.orElse_none,Option.bind_some]
        rw [run]
        simp only [tick,base,selected]
        rw [run_add,all]
        exact finish_tick k cap fuel _ _ _

private theorem step_sum {ps : List Query} {f g : Query → Nat}
    (bounded : ∀ p ∈ ps,f p ≤ 2*g p) : (ps.map f).sum ≤ 2 * (ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (bounded p List.mem_cons_self) (ih (fun q h => bounded q (List.mem_cons_of_mem _ h)))

theorem steps_le (k cap fuel : Nat) (q : Query) :
    steps k cap fuel q ≤ 2 * fullVisits k cap fuel q := by
  induction fuel generalizing q with
  | zero =>
    change 1 ≤ 2
    decide
  | succ fuel ih =>
    cases base : Conditioned.solve k cap q with
    | some b => simp [steps,fullVisits,base]
    | none =>
      cases chosen : choose k q with
      | none => simp [steps,fullVisits,base,chosen]
      | some plan =>
        have count : ((keys plan.2).map (steps k cap fuel)).sum ≤
            2 * ((keys plan.2).map (fullVisits k cap fuel)).sum :=
          step_sum (fun p _ => ih p)
        simp only [steps,fullVisits,base,Option.isSome_none,Bool.false_eq_true,ite_false,chosen,Nat.mul_add]
        omega

def execute (k cap : Nat) (q : Query) : Option Bool :=
  let initial : State := ([.inl (observationRank q,q)],[])
  ((run k cap (2 * fullCallBudget k (encQuery q).length) initial).2).headD none

theorem execute_eq (k cap : Nat) (q : Query) : execute k cap q = solve k cap q := by
  have fit := (steps_le k cap (observationRank q) q).trans
    (Nat.mul_le_mul_left 2 (fullVisits_encoded_bound k cap (observationRank q) q))
  obtain ⟨extra,more⟩ := Nat.exists_eq_add_of_le fit
  unfold execute solve
  dsimp only
  rw [more,run_add]
  have first := run_visit k cap (observationRank q) q [] []
  simp only [first,run_idle,List.headD_cons]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack