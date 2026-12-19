import ResidualPhaseProductPlan

namespace CanonicalResidual.ProjectionWidth.ProductPlan

open Cslib.Logic.PL
open Unate (Phases model)
open ProductZone (Board Entry Counter formula board chooseAnswer solvable)
open SharedProduct (Prepared short)

abbrev Scan := Board × Table

def stage (es : Board) (rs : CNF Nat) : Scan := (es,solveKeys (schedule es rs))

theorem stage_certified {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) (rs : CNF Nat) :
    Certified (stage (board d) rs).2 := by
  apply solveKeys_correct
  intro q hq
  obtain ⟨r,_,hr⟩ := schedule_mem.mp hq
  obtain ⟨_,e,used,rfl⟩ := requests_members hr
  exact ProductZone.local_binary shape (ProductZone.affected_spec.mp used).1

def answers (s : Scan) (r : Clause Nat) : List (Option Bool) :=
  (requests s.1 r).map (reuse s.2)

def probe (s : Scan) (r : Clause Nat) : Option Bool :=
  if Unate.consistent r then chooseAnswer true (answers s r) else some true

theorem probe_exact {d : Prepared} (sat : (short d).Satisfiable) {t : Table} (valid : Certified t)
    {r : Clause Nat} {b : Bool} (done : probe (board d,t) r = some b) :
    b = true ↔ ¬ Counter (short d) r := by
  unfold probe at done
  split at done
  · rename_i good
    have details (q : Key) (_ : q ∈ requests (board d) r) {a : Bool}
        (ha : reuse t q = some a) : a = true ↔ ¬ Counter (formula q.1) q.2 :=
      reuse_correct valid ha
    have all := ProductZone.chooseAnswer_exact details done
    rw [ProductZone.counter_iff_affected sat good]
    constructor
    · intro yes localFailures
      obtain ⟨q,hq,bad⟩ := all.mp yes
      obtain ⟨_,e,he,rfl⟩ := requests_members hq
      apply bad
      simpa only [Counter,pins_eval] using localFailures e he
    · intro no
      apply all.mpr
      by_contra! everywhere
      apply no
      intro e he
      simpa only [Counter,pins_eval] using everywhere (e,pins e r) (request_mem good he)
  · rename_i bad
    cases Option.some.inj done
    exact ⟨fun _ h => bad (ProductZone.consistent_of_counter h),fun _ => rfl⟩

theorem probe_total {s : Scan} {r : Clause Nat}
    (known : ∀ q ∈ requests s.1 r, (reuse s.2 q).isSome = true) : (probe s r).isSome = true := by
  unfold probe
  split
  · exact ProductZone.chooseAnswer_total true known
  · rfl

def classify (s : Scan) (rs : CNF Nat) : Option Bool :=
  chooseAnswer false (rs.map (probe s))

def run (d : Prepared) : Option Bool :=
  classify (stage (board d) d.2.2) d.2.2

theorem run_exact {d : Prepared} (sat : (short d).Satisfiable) (shape : ∀ r ∈ d.1, r.length ≤ 2)
    {b : Bool} (done : run d = some b) :
    b = true ↔ ∀ r ∈ d.2.2, ∀ a, (short d).eval a = true → r.eval a = true := by
  let s := stage (board d) d.2.2
  have valid := stage_certified shape d.2.2
  have correct (r : Clause Nat) (_ : r ∈ d.2.2) {t : Bool} (hit : probe s r = some t) :
      t = false ↔ Counter (short d) r := by
    classical
    have yes := probe_exact sat valid hit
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

theorem run_total {d : Prepared}
    (known : let s := stage (board d) d.2.2
      ∀ q ∈ schedule (board d) d.2.2, (reuse s.2 q).isSome = true) :
    (run d).isSome = true := by
  exact ProductZone.chooseAnswer_total false (fun r hr =>
    probe_total (fun q hq => known q (schedule_mem.mpr ⟨r,hr,hq⟩)))

theorem stage_count {d : Prepared} (h : ∀ r ∈ d.2.2, r.length ≤ 4) :
    (stage (board d) d.2.2).2.length ≤ 4 * d.2.2.length := by
  change (solveKeys (schedule (board d) d.2.2)).length ≤ _
  rw [solveKeys_count]
  exact schedule_bound h

theorem prepared_stage_count {p : Phases} (h : Implicate.Binary p) :
    let d := SharedProduct.prepare (Implicate.pair p)
    (stage (board d) d.2.2).2.length ≤ 4 * d.2.2.length := by
  apply stage_count
  intro r hr
  obtain ⟨l,hl,t,ht,rfl⟩ := SharedProduct.in_products.mp (List.mem_filter.mp hr).1
  have first := (Implicate.pair_width h false l (SharedProduct.in_separate_left.mp hl).1).1
  have second := (Implicate.pair_width h true t (SharedProduct.in_separate_right.mp ht).1).1
  exact (List.dedup_sublist _).length_le.trans (by simp only [List.length_append]; omega)

private theorem short_sat {p : Phases} (h : Implicate.Binary p) (sat : solvable p = true) :
    (short (SharedProduct.prepare (Implicate.pair p))).Satisfiable := by
  obtain ⟨a,yes⟩ := (ProductZone.solvable_exact h).mp sat
  exact ⟨a,((SharedProduct.prepare_eval h a).mp yes).1⟩

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then
    if solvable p then run (SharedProduct.prepare (Implicate.pair p)) else some true
  else none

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
      have old : ProductZone.recognize p = some b := by
        rwa [ProductZone.recognize,ite_eq_left small,ite_eq_right unsat]
      exact ProductZone.recognize_exact old
  · contradiction

theorem recognize_total {p : Phases} (h : Implicate.Binary p)
    (known : let d := SharedProduct.prepare (Implicate.pair p)
      let s := stage (board d) d.2.2
      ∀ q ∈ schedule (board d) d.2.2, (reuse s.2 q).isSome = true) :
    (recognize p).isSome = true := by
  rw [recognize,ite_eq_left ((Mixed.binary_spec p).mpr h)]
  split
  · exact run_total known
  · rfl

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
      have old : ProductZone.summarize p = some g := by
        rwa [ProductZone.summarize,ite_eq_left small,ite_eq_right unsat]
      exact ProductZone.summarize_exact old
  · contradiction

end CanonicalResidual.ProjectionWidth.ProductPlan

#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.probe_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.run_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.prepared_stage_count
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.summarize_exact
