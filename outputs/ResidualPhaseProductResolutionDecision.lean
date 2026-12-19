import ResidualPhaseProductResolution
import ResidualPhaseProductPlanPreservation

namespace CanonicalResidual.ProjectionWidth.ProductResolution

open Cslib.Logic.PL
open Unate (Phases model)
open ProductZone (Board Counter board formula chooseAnswer solvable)
open SharedProduct (Prepared short)
open ProductPlan (Table Scan Certified schedule solveKeys)

def addFacts (u : List Key) (ts : Table) : Table :=
  ts ++ (closure u ts).map (fun q => (q,some true))

theorem addFacts_certified {u : List Key} {ts : Table} (sat : Certified ts) :
    Certified (addFacts u ts) := by
  intro q b hit
  rcases List.mem_append.mp hit with old | new
  · exact sat q b old
  · obtain ⟨k,hk,eq⟩ := List.mem_map.mp new
    have same : k = q := congrArg Prod.fst eq
    have bit : true = b := Option.some.inj (congrArg Prod.snd eq)
    subst k
    subst b
    exact ⟨fun _ => closure_sound sat q hk,fun _ => rfl⟩

theorem new_fact {u : List Key} {ts : Table} {q : Key} (hit : q ∈ closure u ts) :
    (q,some true) ∈ addFacts u ts :=
  List.mem_append_right _ (List.mem_map_of_mem hit)

theorem reuse_preserved {u : List Key} {ts : Table} (cert : Certified ts)
    {q : Key} {b : Bool} (done : ProductPlan.reuse ts q = some b) :
    ProductPlan.reuse (addFacts u ts) q = some b := by
  have keep (test : Key × Option Bool → Bool) (hit : ts.any test = true) :
      (addFacts u ts).any test = true := by
    unfold addFacts
    simp [List.any_append,hit]
  by_cases good : ts.any (ProductPlan.coversYes q) = true
  · rw [ProductPlan.reuse,ite_eq_left good] at done
    rw [ProductPlan.reuse,ite_eq_left (keep _ good)]
    exact done
  · have bad : ts.any (ProductPlan.coversNo q) = true := by
      unfold ProductPlan.reuse at done
      rw [ite_eq_right good] at done
      split at done
      · assumption
      · contradiction
    have value : b = false := by
      rw [ProductPlan.reuse,ite_eq_right good,ite_eq_left bad] at done
      exact (Option.some.inj done).symm
    have no : ¬ (addFacts u ts).any (ProductPlan.coversYes q) = true := by
      intro hit
      have fresh : ProductPlan.reuse (addFacts u ts) q = some true := by
        rw [ProductPlan.reuse,ite_eq_left hit]
      exact Bool.false_ne_true
        (value.symm.trans ((ProductPlan.reuse_correct cert done).mpr
          ((ProductPlan.reuse_correct (addFacts_certified cert) fresh).mp rfl)))
    rw [ProductPlan.reuse,ite_eq_right no,ite_eq_left (keep _ bad),value]

def enrich (qs : List Key) : Table := addFacts (candidates qs) (solveKeys qs)

def stage (es : Board) (rs : CNF Nat) : Scan := (es,enrich (schedule es rs))

theorem stage_certified {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) (rs : CNF Nat) :
    Certified (stage (board d) rs).2 :=
  addFacts_certified (ProductPlan.stage_certified shape rs)

def run (d : Prepared) : Option Bool := ProductPlan.classify (stage (board d) d.2.2) d.2.2

theorem stage_keeps_answer {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) (rs : CNF Nat)
    {r : Clause Nat} {b : Bool} (done : ProductPlan.probe (ProductPlan.stage (board d) rs) r = some b) :
    ProductPlan.probe (stage (board d) rs) r = some b := by
  by_cases consistent : Unate.consistent r = true
  · simp only [ProductPlan.probe,consistent,ite_true,ProductPlan.answers,ProductPlan.stage] at done
    simp only [ProductPlan.probe,consistent,ite_true,ProductPlan.answers,stage]
    exact ProductPlan.chooseAnswer_preserves
      (fun _ _ _ h => reuse_preserved (ProductPlan.stage_certified shape rs) h) done
  · simpa [ProductPlan.probe,consistent] using done

theorem run_preserves {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) {b : Bool}
    (done : ProductPlan.run d = some b) : run d = some b :=
  ProductPlan.chooseAnswer_preserves (fun _ _ _ h => stage_keeps_answer shape d.2.2 h) done

theorem run_exact {d : Prepared} (sat : (short d).Satisfiable) (shape : ∀ r ∈ d.1, r.length ≤ 2)
    {b : Bool} (done : run d = some b) :
    b = true ↔ ∀ r ∈ d.2.2, ∀ a, (short d).eval a = true → r.eval a = true := by
  let s := stage (board d) d.2.2
  have correct (r : Clause Nat) (_ : r ∈ d.2.2) {t : Bool} (hit : ProductPlan.probe s r = some t) :
      t = false ↔ Counter (short d) r := by
    classical
    have yes := ProductPlan.probe_exact sat (stage_certified shape d.2.2) hit
    cases t <;> simp_all
  have outcome := ProductZone.chooseAnswer_exact correct done
  constructor
  · intro yes r hr
    apply ProductZone.not_counter.mp
    intro bad
    exact Bool.false_ne_true ((outcome.mpr ⟨r,hr,bad⟩).symm.trans yes)
  · intro all
    cases b
    · obtain ⟨r,hr,contra⟩ := outcome.mp rfl
      exact (ProductZone.not_counter.mpr (all r hr) contra).elim
    · rfl

theorem prepared_round_bound {p : Phases} (h : Implicate.Binary p) :
    let d := SharedProduct.prepare (Implicate.pair p)
    let qs := schedule (board d) d.2.2
    let u := candidates qs
    u.length - (seed u (solveKeys qs)).length ≤ 64 * d.2.2.length := by
  let d := SharedProduct.prepare (Implicate.pair p)
  let qs := schedule (board d) d.2.2
  let u := candidates qs
  have stageBound := ProductPlan.prepared_stage_count h
  change (solveKeys qs).length ≤ 4 * d.2.2.length at stageBound
  rw [ProductPlan.solveKeys_count] at stageBound
  have cap := candidates_count qs
  change u.length - (seed u (solveKeys qs)).length ≤ 64 * d.2.2.length
  change u.length ≤ 16 * qs.length at cap
  omega

private theorem short_sat {p : Phases} (h : Implicate.Binary p) (sat : solvable p = true) :
    (short (SharedProduct.prepare (Implicate.pair p))).Satisfiable := by
  obtain ⟨a,yes⟩ := (ProductZone.solvable_exact h).mp sat
  exact ⟨a,((SharedProduct.prepare_eval h a).mp yes).1⟩

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then
    if solvable p then run (SharedProduct.prepare (Implicate.pair p)) else some true
  else none

theorem recognize_preserves {p : Phases} {b : Bool} (done : ProductPlan.recognize p = some b) :
    recognize p = some b := by
  by_cases small : Mixed.binary p = true
  · by_cases sat : solvable p = true
    · have shape := SharedProduct.context_binary ((Mixed.binary_spec p).mp small)
      simp only [ProductPlan.recognize,small,sat,ite_true] at done
      simp only [recognize,small,sat,ite_true]
      exact run_preserves shape done
    · simpa [recognize,ProductPlan.recognize,small,sat] using done
  · simp [ProductPlan.recognize,small] at done

theorem recognize_exact {p : Phases} {b : Bool} (done : recognize p = some b) :
    b = true ↔ Unate.WidthThree p := by
  unfold recognize at done
  split at done
  · rename_i small
    have h := (Mixed.binary_spec p).mp small
    split at done
    · rename_i sat
      exact (run_exact (short_sat h sat) (SharedProduct.context_binary h) done).trans
        (SharedProduct.width_iff_long_entailed h).symm
    · rename_i unsat
      have old : ProductPlan.recognize p = some b := by
        rwa [ProductPlan.recognize,ite_eq_left small,ite_eq_right unsat]
      exact ProductPlan.recognize_exact old
  · contradiction

def emit (d : Prepared) : Option (CNF Nat) :=
  if run d == some true then some (short d) else none

def summarize (p : Phases) : Option (CNF Nat) :=
  if Mixed.binary p then
    if solvable p then emit (SharedProduct.prepare (Implicate.pair p)) else some [[]]
  else none

theorem summarize_exact {p : Phases} {g : CNF Nat} (done : summarize p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ Unate.names p ∧ ∀ a, g.eval a = true ↔ model p a := by
  unfold summarize at done
  split at done
  · rename_i small
    have h := (Mixed.binary_spec p).mp small
    split at done
    · rename_i sat
      unfold emit at done
      split at done
      · rename_i yes
        have every := (run_exact (short_sat h sat) (SharedProduct.context_binary h)
          (beq_iff_eq.mp yes)).mp rfl
        cases Option.some.inj done
        refine ⟨SharedProduct.short_width h,SharedProduct.short_scope h,fun a => ?_⟩
        constructor
        · intro hs
          exact (SharedProduct.prepare_eval h a).mpr
            ⟨hs,(CNF.eval_eq_true_iff ..).mpr (fun r hr => every r hr a hs)⟩
        · exact fun hm => ((SharedProduct.prepare_eval h a).mp hm).1
      · contradiction
    · rename_i unsat
      have old : ProductPlan.summarize p = some g := by
        rwa [ProductPlan.summarize,ite_eq_left small,ite_eq_right unsat]
      exact ProductPlan.summarize_exact old
  · contradiction

end CanonicalResidual.ProjectionWidth.ProductResolution

#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.addFacts_certified
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.prepared_round_bound
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.recognize_preserves
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.summarize_exact
