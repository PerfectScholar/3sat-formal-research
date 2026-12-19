import ResidualAffineFrameHullExact
import ResidualAffineFrameFeedbackNative

/-! An affine system of relative rank at most one only asks for one bit of the binary model set. -/
namespace CanonicalResidual.AffineFrameRankOne

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineFrameConsequences (hull hull_entails_exact hull_holds)
open AffineClauseVolume (Satisfiable)
open AffineBinaryAbsorption (binary prune solveBinary solveBinary_exact)

abbrev Eqn := AffineEquation Nat
abbrev Boards := XORSAT.System × XORSAT.System

def RelativeRankAtMostOne (p : Boards) : Prop :=
  ∃ e : Eqn, ∀ a, p.1.Holds a → (p.2.Holds a ↔ e.Holds a)

def pivot (p : Boards) : Option Eqn := p.2.find? fun e => !AffineWidthTwo.implies (p.1,e)

def one (p : Boards) : Option Eqn :=
  match pivot p with
  | none => some ⟨[],false⟩
  | some e => if p.2.all (fun r => AffineWidthTwo.implies (e :: p.1,r)) then some e else none

private theorem cons_holds (e : Eqn) (H : XORSAT.System) (a : Nat → Bool) :
    AffineSystem.Holds (e :: H) a ↔ e.Holds a ∧ H.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_cons]

private theorem append_holds (E H : XORSAT.System) (a : Nat → Bool) :
    (E ++ H).Holds a ↔ E.Holds a ∧ H.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

private theorem empty_pivot {p : Boards} (h : pivot p = none) {e : Eqn} (used : e ∈ p.2) :
    AffineWidthTwo.implies (p.1,e) = true := by
  have test := List.find?_eq_none.mp h e used
  simpa using test

theorem one_spec {p : Boards} {e : Eqn} (got : one p = some e) :
    (e.vars = [] ∨ e ∈ p.2) ∧ ∀ a, p.1.Holds a → (p.2.Holds a ↔ e.Holds a) := by
  cases h : pivot p with
  | none =>
    have eq : (⟨[],false⟩ : Eqn) = e := by simpa [one,h] using got
    subst e
    refine ⟨Or.inl rfl,fun a H => ⟨fun _ => rfl,fun _ r hr => ?_⟩⟩
    exact (AffineWidthTwo.implies_exact _ _).mp (empty_pivot h hr) a H
  | some q =>
    have used : q ∈ p.2 := List.mem_of_find?_eq_some h
    by_cases all : p.2.all (fun r => AffineWidthTwo.implies (q :: p.1,r)) = true
    · have eq : q = e := by simpa [one,h,all] using got
      subst e
      refine ⟨Or.inr used,fun a H => ⟨fun E => E q used,fun yes r hr => ?_⟩⟩
      exact (AffineWidthTwo.implies_exact _ _).mp (List.all_eq_true.mp all r hr) a
        ((cons_holds _ _ _).mpr ⟨yes,H⟩)
    · simp [one,h,all] at got

private theorem opposite_value {e : Eqn} {a : Nat → Bool} (miss : ¬ e.Holds a) :
    (e.vars.map a).sum = !e.rhs := by
  have different : (e.vars.map a).sum ≠ e.rhs := miss
  cases h : (e.vars.map a).sum <;> cases t : e.rhs <;> simp_all

private theorem equivalent_on_frame {H : XORSAT.System} {e q : Eqn}
    (imp : ∀ a, H.Holds a → q.Holds a → e.Holds a)
    {x : Nat → Bool} (hx : H.Holds x) (off : ¬ e.Holds x)
    {y : Nat → Bool} (hy : H.Holds y) (on : q.Holds y)
    {a : Nat → Bool} (ha : H.Holds a) (yes : e.Holds a) : q.Holds a := by
  by_contra no
  have offQ : ¬ q.Holds x := fun h => off (imp x hx h)
  let b (v : Nat) := a v + x v + y v
  have model : H.Holds b := AffineWidthTwo.mix3 ha hx hy
  have onQ : q.Holds b := by
    change (q.vars.map (fun v => a v + x v + y v)).sum = q.rhs
    have value : (q.vars.map y).sum = q.rhs := on
    rw [List.sum_map_add,List.sum_map_add,opposite_value no,opposite_value offQ,value]
    cases q.rhs <;> decide
  have offE : ¬ e.Holds b := by
    change (e.vars.map (fun v => a v + x v + y v)).sum ≠ e.rhs
    have valueA : (e.vars.map a).sum = e.rhs := yes
    have valueY : (e.vars.map y).sum = e.rhs := imp y hy on
    rw [List.sum_map_add,List.sum_map_add,valueA,opposite_value off,valueY]
    cases e.rhs <;> decide
  exact offE (imp b model onQ)

theorem one_complete {p : Boards} (consistent : XORSAT.Satisfiable (p.2 ++ p.1))
    (rank : RelativeRankAtMostOne p) : (one p).isSome = true := by
  cases h : pivot p with
  | none => simp [one,h]
  | some e =>
    obtain ⟨q,equiv⟩ := rank
    obtain ⟨y,both⟩ := consistent
    obtain ⟨E,H⟩ := (append_holds _ _ _).mp both
    have present : e ∈ p.2 := List.mem_of_find?_eq_some h
    have imp (a : Nat → Bool) (model : p.1.Holds a) (yes : q.Holds a) : e.Holds a :=
      ((equiv a model).mpr yes) e present
    have missing : ¬ ∀ a, p.1.Holds a → e.Holds a := by
      intro all
      have test : AffineWidthTwo.implies (p.1,e) = false := by
        simpa only [Bool.not_eq_true'] using
          (List.find?_some (p := fun e => !AffineWidthTwo.implies (p.1,e)) h)
      exact Bool.noConfusion (test.symm.trans ((AffineWidthTwo.implies_exact _ _).mpr all))
    push Not at missing
    obtain ⟨x,hx,off⟩ := missing
    have all : p.2.all (fun r => AffineWidthTwo.implies (e :: p.1,r)) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      apply (AffineWidthTwo.implies_exact _ _).mpr
      intro a model
      obtain ⟨yes,ha⟩ := (cons_holds _ _ _).mp model
      have proof := equivalent_on_frame imp hx off H ((equiv y H).mp E) ha yes
      exact (equiv a ha).mpr proof r hr
    simp [one,h,all]

def check (p : Boards) : Option Bool :=
  if XORSAT.solve (p.2 ++ p.1) then (one p).map (fun _ => true) else some false

theorem check_recognizes (p : Boards) :
    (check p).isSome = true ↔ RelativeRankAtMostOne p := by
  cases h : XORSAT.solve (p.2 ++ p.1)
  · have no : ¬ XORSAT.Satisfiable (p.2 ++ p.1) := by
      intro model
      have yes := (XORSAT.solve_eq_true_iff _).mpr model
      simp [h] at yes
    refine ⟨fun _ => ⟨⟨[],true⟩,fun a H => ?_⟩,fun _ => by simp [check,h]⟩
    refine ⟨fun E => (no ⟨a,(append_holds _ _ _).mpr ⟨E,H⟩⟩).elim,?_⟩
    simp [AffineEquation.Holds,Bool.zero_eq_false]
  · have consistent := (XORSAT.solve_eq_true_iff _).mp h
    simp only [check,h,ite_true,Option.isSome_map]
    constructor
    · intro found
      obtain ⟨e,got⟩ := Option.isSome_iff_exists.mp found
      exact ⟨e,(one_spec got).2⟩
    · exact one_complete consistent

theorem check_exact {f : CNF Nat} {E : XORSAT.System} {b : Bool}
    (width : ∀ r ∈ f, r.length ≤ 2) (scope : ∀ e ∈ E, e.vars ⊆ f.vars)
    (reply : check (hull f,E) = some b) : b = true ↔ Satisfiable (E,f) := by
  cases h : XORSAT.solve (E ++ hull f)
  · have eq : false = b := by simpa [check,h] using reply
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,linear,ordinary⟩
    have consistent := (XORSAT.solve_eq_true_iff _).mpr
      ⟨a,(append_holds _ _ _).mpr ⟨linear,hull_holds width ordinary⟩⟩
    simp [h] at consistent
  · cases found : one (hull f,E) with
    | none => simp [check,h,found] at reply
    | some e =>
      have eq : true = b := by simpa [check,h,found] using reply
      subst b
      refine iff_of_true rfl ?_
      have spec := one_spec found
      have visible : e.vars ⊆ f.vars := by
        rcases spec.1 with empty | used
        · simp [empty]
        · exact scope e used
      obtain ⟨a,both⟩ := (XORSAT.solve_eq_true_iff _).mp h
      obtain ⟨E,H⟩ := (append_holds _ _ _).mp both
      have existsModel : ∃ c, f.eval c = true ∧ e.Holds c := by
        by_contra missing
        have denials : ∀ c, f.eval c = true → (AffineWidthTwo.negate e).Holds c :=
          fun c sat => (AffineWidthTwo.negate_exact _ _).mpr (fun yes => missing ⟨c,sat,yes⟩)
        have bad := (hull_entails_exact width (AffineWidthTwo.negate e) visible).mpr denials a H
        exact (AffineWidthTwo.negate_exact _ _).mp bad ((spec.2 a H).mp E)
      obtain ⟨c,sat,q⟩ := existsModel
      exact ⟨c,(spec.2 c (hull_holds width sat)).mpr q,sat⟩

private abbrev projection (s : State) : XORSAT.System := (AffineAbsorption.project (s,[])).1

def rankSolve (s : State) : Option Bool :=
  if s.2.all binary then check (hull s.2,projection s) else none

theorem rankSolve_recognizes (s : State) (width : ∀ r ∈ s.2, r.length ≤ 2) :
    (rankSolve s).isSome = true ↔ RelativeRankAtMostOne (hull s.2,projection s) := by
  have yes : s.2.all binary = true := List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  simpa only [rankSolve,yes,ite_true] using check_recognizes (hull s.2,projection s)

theorem single_equation_decided (f : CNF Nat) (e : Eqn) (width : ∀ r ∈ f, r.length ≤ 2) :
    (rankSolve ([e],f)).isSome = true := by
  let rows := projection ([e],f)
  have short : rows.length ≤ 1 := AffineRows.project_length [e] _
  apply (rankSolve_recognizes ([e],f) width).mpr
  change RelativeRankAtMostOne (hull f,rows)
  rcases rows with _ | ⟨q,_ | ⟨r,rest⟩⟩
  · exact ⟨⟨[],false⟩,fun _ _ => by simp [AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]⟩
  · exact ⟨q,fun _ _ => by simp [AffineSystem.Holds]⟩
  · simp at short

theorem rankSolve_exact {s : State} {b : Bool} (reply : rankSolve s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : s.2.all binary = true
  · have width : ∀ r ∈ s.2, r.length ≤ 2 := fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp yes r hr)
    have visible : ∀ e ∈ projection s, e.vars ⊆ s.2.vars := by
      intro e he v hv
      let hidden := AffineAbsorption.hidden (s,[])
      have live := (AffineRows.project_board s.1 hidden e he).subset hv
      by_contra miss
      have forgotten : v ∈ hidden := by simp [hidden,AffineAbsorption.hidden,live,miss]
      exact (AffineRows.project_omits s.1 _ forgotten e he) hv
    have exactness := check_exact width visible (by simpa [rankSolve,yes] using reply)
    have lift : Satisfiable (projection s,s.2) ↔ Satisfiable s := by
      constructor
      · rintro ⟨a,affine,sat⟩
        obtain ⟨c,agree,model⟩ := (AffineRows.project_exact _ _ a).mp affine
        have same : s.2.eval c = s.2.eval a := CNF.eval_congr fun v hv =>
          agree v (by simp [AffineAbsorption.hidden,hv])
        exact ⟨c,model,same.trans sat⟩
      · rintro ⟨a,model,sat⟩
        exact ⟨a,(AffineRows.project_exact _ _ a).mpr ⟨a,fun _ _ => rfl,model⟩,sat⟩
    exact exactness.trans lift
  · simp [rankSolve,yes] at reply

def solveState (s : State) : Option Bool :=
  match solveBinary s with
  | some b => some b
  | none => rankSolve s

theorem solveState_exact {s : State} {b : Bool} (reply : solveState s = some b) :
    b = true ↔ Satisfiable s := by
  cases old : solveBinary s with
  | none => exact rankSolve_exact (by simpa [solveState,old] using reply)
  | some c =>
    have eq : c = b := by simpa [solveState,old] using reply
    subst b
    exact solveBinary_exact old

def prepare (f : CNF Nat) : State := prune (AffineFrameFeedback.enrich (AffineAbsorption.reduce (f,[])))

def decideCNF (f : CNF Nat) : Option Bool := solveState (prepare f)

theorem decideCNF_retains {f : CNF Nat} {b : Bool} (old : AffineFrameFeedback.decideCNF f = some b) :
    decideCNF f = some b := by
  change solveBinary (prepare f) = some b at old
  simp [decideCNF,solveState,old]

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (reply : decideCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  let s := AffineAbsorption.reduce (f,[])
  have exactness : Satisfiable (prepare f) ↔ Satisfiable s := by
    have trim : Satisfiable (prune (AffineFrameFeedback.enrich s)) ↔ Satisfiable (AffineFrameFeedback.enrich s) := by
      let t := AffineFrameFeedback.enrich s
      change (∃ a, t.1.Holds a ∧ (prune t).2.eval a = true) ↔ ∃ a, t.1.Holds a ∧ t.2.eval a = true
      exact exists_congr fun a => and_congr_right (AffineBinaryAbsorption.prune_exact t a)
    exact trim.trans (exists_congr (AffineFrameFeedback.enrich_exact s))
  have init : Satisfiable s ↔ f.Satisfiable := by
    simpa [s,Satisfiable] using AffineAbsorption.reduce_context (f,[]) [] (by
      intro v hv
      simp [CNF.mem_vars] at hv)
  exact (solveState_exact reply).trans (exactness.trans init)

end CanonicalResidual.AffineFrameRankOne
