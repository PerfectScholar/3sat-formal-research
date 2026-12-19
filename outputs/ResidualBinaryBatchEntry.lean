import ResidualBinaryBatchNative
import ResidualBinaryFixedPoint
import ResidualBinarySaturationEntry

/-! Feed the bounded joint rule the residual of the single-row saturation. -/
namespace CanonicalResidual.BatchBinary

open BoundaryStates Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

theorem run_in_context {q : Batch} {g : CNF Nat} (found : run q = some g)
    (rest : CNF Nat) (x : Nat → Bool) :
    CNF.eval x (g ++ rest) = CNF.eval x ((q.1 ++ q.2) ++ rest) := by
  simp only [CNF.eval_append,(run_sound found).2 x]

def tryBatch (f : CNF Nat) : Option Bool :=
  (run (LocalBinary.saturate f)).map TwoSAT.solve

theorem tryBatch_poly : ComputableInPolyTime tryBatch encCNF (encOption encBool) :=
  optionMapWithInput (f := fun (_ : CNF Nat) g => TwoSAT.solve g) (run_poly.comp LocalBinary.saturate_poly)
    (TwoSAT.computableInPolyTime_solve.comp (snd encCNF encCNF))

private theorem answer_correct (f g : CNF Nat) (answer : run (LocalBinary.saturate f) = some g) :
    TwoSAT.solve g = true ↔ f.Satisfiable := by
  have spec := run_sound answer
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have same : g.Satisfiable ↔ f.Satisfiable := by
    apply exists_congr
    intro x
    rw [spec.2 x,← show (LocalBinary.output (LocalBinary.saturate f)).eval x =
      CNF.eval x ((LocalBinary.saturate f).1 ++ (LocalBinary.saturate f).2) from rfl]
    rw [(LocalBinary.saturate_preserves f x).2]
  exact (and_iff_right spec.1).trans same

theorem tryBatch_correct (f : CNF Nat) (b : Bool) (found : tryBatch f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : run (LocalBinary.saturate f) with
  | none => simp [tryBatch,h] at found
  | some g =>
    have same : TwoSAT.solve g = b := by simpa [tryBatch,h] using found
    rw [← same]
    exact answer_correct f g h

private def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

def decideWithBatch (k cap : Nat) (f : CNF Nat) : Bool :=
  if widthTest f then
    let s := LocalBinary.saturate f
    match run s with
    | some g => TwoSAT.solve g
    | none => InterfaceRepairs.decideWithRepairs k cap (LocalBinary.output s)
  else false

theorem decideWithBatch_correct (k cap : Nat) (f : CNF Nat) :
    decideWithBatch k cap f = true ↔ f ∈ ThreeSAT := by
  have tested : widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [widthTest,List.all_eq_true]
  cases guard : widthTest f with
  | false =>
    have wide : ¬(∀ r ∈ f, r.length ≤ 3) := by rw [← tested,guard]; decide
    simp [decideWithBatch,guard,ThreeSAT,wide]
  | true =>
    have width := tested.mp guard
    have member : f ∈ ThreeSAT ↔ f.Satisfiable := and_iff_right width
    rw [member]
    simp only [decideWithBatch,guard,ite_true]
    cases h : run (LocalBinary.saturate f) with
    | some g =>
      exact answer_correct f g h
    | none =>
      change InterfaceRepairs.decideWithRepairs k cap (LocalBinary.output (LocalBinary.saturate f)) = true
        ↔ f.Satisfiable
      rw [InterfaceRepairs.decideWithRepairs_correct]
      change ((∀ c ∈ LocalBinary.output (LocalBinary.saturate f), c.length ≤ 3) ∧
          (LocalBinary.output (LocalBinary.saturate f)).Satisfiable) ↔ f.Satisfiable
      exact (and_iff_right (LocalBinary.saturate_width f width)).trans (LocalBinary.saturate_sat f)

def jointExample : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)]]

private theorem joint_semantic (x : Nat → Bool) :
    jointExample.eval x = CNF.eval x [[(0,true),(1,true)]] := by
  cases a : x 0 <;> cases b : x 1 <;> cases c : x 2 <;>
    simp [jointExample,CNF.eval_cons,Clause.eval_cons,Literal.eval,a,b,c]

private theorem exact_of_binary {f g : CNF Nat} (width : LocalBinary.Binary g)
    (same : ∀ x : Nat → Bool, f.eval x = g.eval x) :
    ∃ h : CNF Nat, LocalBinary.Binary h ∧
      ∀ x, GuardedCoreProjection.Projects h f.vars x ↔ f.eval x = true := by
  apply (SemanticBinary.exact_binary_iff f).mpr
  intro a b c ha hb hc
  rw [same]
  exact BinaryCoreSummary.widthTwo_majority g width
    a b c ((same a).symm.trans ha) ((same b).symm.trans hb) ((same c).symm.trans hc)

theorem succeeds_beyond_single_rows :
    (LocalBinary.saturate jointExample).2.length = 2 ∧
      ∃ g, run (LocalBinary.saturate jointExample) = some g := by
  have localFixed : LocalBinary.Fixed (LocalBinary.start jointExample) := by
    apply LocalBinary.fixed_of_distinct_rows
    have checked : jointExample.all (fun r => decide
        (r.length = 3 ∧ (DistinctSupports.support r).card = 3)) = true := by decide
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)
  rw [LocalBinary.saturate_of_fixed _ localFixed]
  refine ⟨by decide,?_⟩
  apply run_complete (by decide) (by decide)
  change ∃ g : CNF Nat, LocalBinary.Binary g ∧
    ∀ a, GuardedCoreProjection.Projects g jointExample.vars a ↔ jointExample.eval a = true
  have narrow : LocalBinary.Binary [[(0,true),(1,true)]] := by simp [LocalBinary.Binary]
  exact exact_of_binary narrow joint_semantic

theorem exact_pool_count (todo : CNF Nat) (width : ∀ r ∈ todo, r.length = 3) :
    (choices todo).length = 3^todo.length := by
  have fold (rows : CNF Nat) (pool : Pool) (each : ∀ r ∈ rows, r.length = 3) :
      (rows.foldl expand pool).length = pool.length*3^rows.length := by
    induction rows generalizing pool with
    | nil => simp
    | cons r rest ih =>
      rw [List.foldl_cons,ih _ (fun c used => each c (List.mem_cons_of_mem _ used)),
        expand_length,each r List.mem_cons_self]
      simp only [List.length_cons,pow_succ]
      ac_rfl
  simpa [choices] using fold todo [[]] width

private theorem fold_cap (limit : Nat) (todo : CNF Nat) (state : Option Pool)
    (before : ∀ p, state = some p → p.length ≤ limit) :
    ∀ p, todo.foldl (expandBounded limit) state = some p → p.length ≤ limit := by
  induction todo generalizing state with
  | nil => exact before
  | cons r rest ih =>
    apply ih (expandBounded limit state r)
    intro after accepted
    cases state with
    | none => simp [expandBounded] at accepted
    | some pool =>
      by_cases fits : pool.length*r.length ≤ limit
      · have same : expand pool r = after := by simpa [expandBounded,fits] using accepted
        rw [← same,expand_length]
        exact fits
      · simp [expandBounded,fits] at accepted

theorem enumerate_exceeds {limit : Nat} {todo : CNF Nat} (width : ∀ r ∈ todo, r.length = 3)
    (beyond : limit < 3^todo.length) : enumerate limit todo = none := by
  cases option : enumerate limit todo with
  | none => rfl
  | some pool =>
    have smallest := fold_cap limit todo _ (by
      intro p found
      by_cases starts : 1 ≤ limit
      · have same : ([[]] : Pool) = p := by simpa [starts] using found
        simpa [← same] using starts
      · simp [starts] at found) pool option
    rw [enumerate_same limit todo option,exact_pool_count todo width] at smallest
    exact False.elim ((Nat.not_le_of_lt beyond) smallest)

theorem run_refuses_excess {q : Batch} (wide : ∀ r ∈ q.2, r.length = 3)
    (limit : capacity q < 3^q.2.length) : run q = none := by
  have blocked := enumerate_exceeds wide limit
  simp [run,summarize,blocked]

def repeatedExample : CNF Nat := jointExample ++ (jointExample ++ jointExample)

theorem budget_refuses_exact_example :
    run ([],repeatedExample) = none ∧
      ∃ h : CNF Nat, LocalBinary.Binary h ∧
        ∀ x, GuardedCoreProjection.Projects h repeatedExample.vars x ↔ repeatedExample.eval x = true := by
  have rows : ∀ r ∈ repeatedExample, r.length = 3 := by
    have computed : repeatedExample.all (fun row => decide (row.length = 3)) = true := by decide
    exact fun r used => of_decide_eq_true (List.all_eq_true.mp computed r used)
  have limit : capacity ([],repeatedExample) < 3^repeatedExample.length := by decide
  constructor
  · exact run_refuses_excess rows limit
  · have narrow : LocalBinary.Binary [[(0,true),(1,true)]] := by simp [LocalBinary.Binary]
    exact exact_of_binary narrow (fun x => by simpa [repeatedExample,CNF.eval_append, Bool.and_self] using joint_semantic x)

theorem guarded_joint_exceeds_automatic_budget :
    let q := LocalBinary.start LocalBinary.guardedFixture
    run q = none ∧ ∃ g, summarize (3^q.2.length) q = some g := by
  let f := LocalBinary.guardedFixture
  let q := LocalBinary.start f
  have valid : shape q = true := by decide
  obtain ⟨narrow,wide⟩ := (shape_iff q).mp valid
  have limit : capacity q < 3^q.2.length := by decide
  refine ⟨run_refuses_excess wide limit,(summarize_iff narrow wide (Nat.le_refl _)).mpr ?_⟩
  have closed := (SemanticBinary.exact_binary_iff f).mp LocalBinary.guardedFixture_exact_binary.1
  have exact_ (x : Nat → Bool) : CNF.eval x (q.1 ++ q.2) = f.eval x := LocalBinary.start_eval f x
  apply (SemanticBinary.exact_binary_iff (q.1 ++ q.2)).mpr
  intro a b c ha hb hc
  exact (exact_ _).trans (closed a b c ((exact_ a).symm.trans ha)
    ((exact_ b).symm.trans hb) ((exact_ c).symm.trans hc))

end CanonicalResidual.BatchBinary

#print axioms CanonicalResidual.BatchBinary.tryBatch_poly
#print axioms CanonicalResidual.BatchBinary.decideWithBatch_correct
#print axioms CanonicalResidual.BatchBinary.succeeds_beyond_single_rows
#print axioms CanonicalResidual.BatchBinary.budget_refuses_exact_example
#print axioms CanonicalResidual.BatchBinary.guarded_joint_exceeds_automatic_budget
