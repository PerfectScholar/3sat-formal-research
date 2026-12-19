import ResidualPhaseProductAlphabet

namespace CanonicalResidual.ProjectionWidth.ProductAlphabet

open Cslib.Logic.PL
open Unate (Phases model)
open ProductZone (Board Counter board solvable)
open SharedProduct (Prepared short)
open ProductPlan (Table Scan Certified schedule solveKeys)

def enrich (qs : List Key) : Table := ProductResolution.addFacts (extend qs) (solveKeys qs)

def stage (es : Board) (rs : CNF Nat) : Scan := (es,enrich (schedule es rs))

theorem stage_certified {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) (rs : CNF Nat) :
    Certified (stage (board d) rs).2 :=
  ProductResolution.addFacts_certified (ProductPlan.stage_certified shape rs)

theorem reuse_mono {t s : Table} (ht : Certified t) (hs : Certified s) (sub : t ⊆ s)
    {q : Key} {b : Bool} (done : ProductPlan.reuse t q = some b) :
    ProductPlan.reuse s q = some b := by
  have move (test : Key × Option Bool → Bool) (hit : t.any test = true) : s.any test = true := by
    obtain ⟨x,hx,bits⟩ := List.any_eq_true.mp hit
    exact List.any_eq_true.mpr ⟨x,sub hx,bits⟩
  by_cases entails : t.any (ProductPlan.coversYes q) = true
  · rw [ProductPlan.reuse,ite_eq_left entails] at done
    rw [ProductPlan.reuse,ite_eq_left (move _ entails)]
    exact done
  · have bad : t.any (ProductPlan.coversNo q) = true := by
      have evidence := done
      rw [ProductPlan.reuse,ite_eq_right entails] at evidence
      split at evidence
      · assumption
      · contradiction
    have value : b = false := by
      have evidence := done
      rw [ProductPlan.reuse,ite_eq_right entails,ite_eq_left bad] at evidence
      exact (Option.some.inj evidence).symm
    have no : ¬ s.any (ProductPlan.coversYes q) = true := by
      intro hit
      have fresh : ProductPlan.reuse s q = some true := by rw [ProductPlan.reuse,ite_eq_left hit]
      exact Bool.false_ne_true (value.symm.trans ((ProductPlan.reuse_correct ht done).mpr
        ((ProductPlan.reuse_correct hs fresh).mp rfl)))
    rw [ProductPlan.reuse,ite_eq_right no,ite_eq_left (move _ bad),value]

theorem kept_facts (qs : List Key) : ProductResolution.enrich qs ⊆ enrich qs := by
  intro rec used
  rcases List.mem_append.mp used with direct | learned
  · exact List.mem_append_left _ direct
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp learned
    exact ProductResolution.new_fact (closure_enlarge (contains_old qs) _ hq)

theorem stage_keeps_answer {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) (rs : CNF Nat)
    {r : Clause Nat} {b : Bool} (done : ProductPlan.probe (ProductResolution.stage (board d) rs) r = some b) :
    ProductPlan.probe (stage (board d) rs) r = some b := by
  by_cases ok : Unate.consistent r = true
  · simp only [ProductPlan.probe,ok,ite_true,ProductPlan.answers,ProductResolution.stage] at done
    simp only [ProductPlan.probe,ok,ite_true,ProductPlan.answers,stage]
    exact ProductPlan.chooseAnswer_preserves
      (fun _ _ _ h => reuse_mono (ProductResolution.stage_certified shape rs)
        (stage_certified shape rs) (kept_facts _) h) done
  · simpa [ProductPlan.probe,ok] using done

def run (d : Prepared) : Option Bool := ProductPlan.classify (stage (board d) d.2.2) d.2.2

theorem run_preserves {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2)
    {b : Bool} (done : ProductResolution.run d = some b) : run d = some b :=
  ProductPlan.chooseAnswer_preserves (fun _ _ _ h => stage_keeps_answer shape d.2.2 h) done

theorem classify_exact {d : Prepared} {ts : Table} (sat : (short d).Satisfiable) (cert : Certified ts)
    {b : Bool} (done : ProductPlan.classify (board d,ts) d.2.2 = some b) :
    b = true ↔ ∀ r ∈ d.2.2, ∀ a, (short d).eval a = true → r.eval a = true := by
  let s : Scan := (board d,ts)
  have correct (r : Clause Nat) (_ : r ∈ d.2.2) {t : Bool}
      (result : ProductPlan.probe s r = some t) : t = false ↔ Counter (short d) r := by
    classical
    have yes := ProductPlan.probe_exact sat cert result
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

theorem run_exact {d : Prepared} (sat : (short d).Satisfiable) (shape : ∀ r ∈ d.1, r.length ≤ 2)
    {b : Bool} (done : run d = some b) :
    b = true ↔ ∀ r ∈ d.2.2, ∀ a, (short d).eval a = true → r.eval a = true :=
  classify_exact sat (stage_certified shape d.2.2) done

theorem scheduled_width {p : Phases} (shape : Implicate.Binary p) :
    let d := SharedProduct.prepare (Implicate.pair p)
    ∀ q ∈ schedule (board d) d.2.2, q.2.length ≤ 4 := by
  intro d q hq
  obtain ⟨r,hr,asked⟩ := ProductPlan.schedule_mem.mp hq
  obtain ⟨_,e,_,rfl⟩ := ProductPlan.requests_members asked
  apply (ProductPlan.pins_length e r).trans
  obtain ⟨l,hl,t,ht,rfl⟩ := SharedProduct.in_products.mp (List.mem_filter.mp hr).1
  have first := (Implicate.pair_width shape false l (SharedProduct.in_separate_left.mp hl).1).1
  have second := (Implicate.pair_width shape true t (SharedProduct.in_separate_right.mp ht).1).1
  exact (List.dedup_sublist _).length_le.trans (by simp only [List.length_append]; omega)

theorem prepared_extend_count {p : Phases} (shape : Implicate.Binary p) :
    let d := SharedProduct.prepare (Implicate.pair p)
    let qs := schedule (board d) d.2.2
    (extend qs).length ≤ ((entries qs).map (fun e =>
      let a := (alphabet qs e).length
      1+a+a^2+a^3+a^4)).sum := by
  intro d qs
  have bound := extend_count qs
  rw [overflow_eq_nil (scheduled_width shape)] at bound
  simpa only [List.length_nil,Nat.zero_add,ProductPlan.alphabet_count] using bound

private theorem short_sat {p : Phases} (h : Implicate.Binary p) (sat : solvable p = true) :
    (short (SharedProduct.prepare (Implicate.pair p))).Satisfiable := by
  obtain ⟨a,yes⟩ := (ProductZone.solvable_exact h).mp sat
  exact ⟨a,((SharedProduct.prepare_eval h a).mp yes).1⟩

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then
    if solvable p then run (SharedProduct.prepare (Implicate.pair p)) else some true
  else none

theorem recognize_preserves {p : Phases} {b : Bool} (done : ProductResolution.recognize p = some b) :
    recognize p = some b := by
  by_cases eligible : Mixed.binary p = true
  · by_cases sat : solvable p = true
    · have shape := SharedProduct.context_binary ((Mixed.binary_spec p).mp eligible)
      simp only [ProductResolution.recognize,eligible,sat,ite_true] at done
      simp only [recognize,eligible,sat,ite_true]
      exact run_preserves shape done
    · simpa [recognize,ProductResolution.recognize,eligible,sat] using done
  · simp [ProductResolution.recognize,eligible] at done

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
      exact ProductResolution.recognize_exact (by
        rwa [ProductResolution.recognize,ite_eq_left small,ite_eq_right unsat])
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
      exact ProductResolution.summarize_exact (by
        rwa [ProductResolution.summarize,ite_eq_left small,ite_eq_right unsat])
  · contradiction

end CanonicalResidual.ProjectionWidth.ProductAlphabet

#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.prepared_extend_count
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.recognize_preserves
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.summarize_exact
