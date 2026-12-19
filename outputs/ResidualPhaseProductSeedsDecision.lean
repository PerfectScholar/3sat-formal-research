import ResidualPhaseProductSeeds

namespace CanonicalResidual.ProjectionWidth.ProductSeeds

open Cslib.Logic.PL
open Unate (Phases model)
open ProductZone (Entry Board board solvable formula)
open SharedProduct (Prepared short)
open ProductPlan (Scan Certified schedule)

def stage (es : Board) (rs : CNF Nat) : Scan := (es,enrich (schedule es rs))

theorem stage_certified {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) (rs : CNF Nat) :
    Certified (stage (board d) rs).2 := enrich_certified (ProductPlan.stage_certified shape rs)

theorem stage_keeps_answer {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) (rs : CNF Nat)
    {r : Clause Nat} {b : Bool} (done : ProductPlan.probe (ProductAlphabet.stage (board d) rs) r = some b) :
    ProductPlan.probe (stage (board d) rs) r = some b := by
  by_cases ok : Unate.consistent r = true
  · simp only [ProductPlan.probe,ok,ite_true,ProductPlan.answers,ProductAlphabet.stage] at done
    simp only [ProductPlan.probe,ok,ite_true,ProductPlan.answers,stage]
    exact ProductPlan.chooseAnswer_preserves
      (fun _ _ _ h => ProductAlphabet.reuse_mono (ProductAlphabet.stage_certified shape rs)
        (stage_certified shape rs) (keeps_old _) h) done
  · simpa [ProductPlan.probe,ok] using done

def run (d : Prepared) : Option Bool := ProductPlan.classify (stage (board d) d.2.2) d.2.2

theorem run_preserves {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) {b : Bool}
    (done : ProductAlphabet.run d = some b) : run d = some b :=
  ProductPlan.chooseAnswer_preserves (fun _ _ _ h => stage_keeps_answer shape d.2.2 h) done

theorem run_exact {d : Prepared} (sat : (short d).Satisfiable) (shape : ∀ r ∈ d.1, r.length ≤ 2)
    {b : Bool} (done : run d = some b) :
    b = true ↔ ∀ r ∈ d.2.2, ∀ a, (short d).eval a = true → r.eval a = true :=
  ProductAlphabet.classify_exact sat (stage_certified shape d.2.2) done

theorem scheduled_entry {d : Prepared} {rs : CNF Nat} {q : Key} (used : q ∈ schedule (board d) rs) :
    q.1 ∈ board d := by
  obtain ⟨r,_,req⟩ := ProductPlan.schedule_mem.mp used
  obtain ⟨_,e,he,rfl⟩ := ProductPlan.requests_members req
  exact (ProductZone.affected_spec.mp he).1

theorem basis_entry {d : Prepared} {rs : CNF Nat} {q : Key}
    (used : q ∈ basis (schedule (board d) rs)) : q.1 ∈ board d := by
  obtain ⟨p,hp,eq⟩ := ProductAlphabet.mem_entries.mp (mem_basis.mp used).1
  exact eq ▸ scheduled_entry hp

theorem basis_scope {d : Prepared} {rs : CNF Nat} {q : Key}
    (used : q ∈ basis (schedule (board d) rs)) {l : Literal Nat} (inside : l ∈ q.2) : l.1 ∈ q.1.1 := by
  rcases q with ⟨e,r⟩
  have eLive := basis_entry used
  have rLive := (mem_basis.mp used).2
  have placed : e ∈ (Component.zones (short d)).map (ProductZone.slice d) := eLive
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp placed
  obtain ⟨rowUsed,m,hm,here⟩ := ProductZone.mem_formula.mp rLive
  exact ProductZone.zone_scope hs rowUsed hm here l inside

theorem alphabet_scope {d : Prepared} {rs : CNF Nat} {e : Entry} {l : Literal Nat}
    (on : let qs := schedule (board d) rs
      l ∈ ProductAlphabet.alphabet (qs ++ basis qs) e) : l.1 ∈ e.1 := by
  obtain ⟨q,hq,equal,hl⟩ := ProductAlphabet.mem_alphabet.mp on
  suffices h : l.1 ∈ q.1.1 by simpa only [equal] using h
  rcases List.mem_append.mp hq with asked | structural
  · obtain ⟨r,_,rq⟩ := ProductPlan.schedule_mem.mp asked
    obtain ⟨_,e',_,rfl⟩ := ProductPlan.requests_members rq
    exact (ProductPlan.mem_pins.mp hl).2
  · exact basis_scope structural hl

theorem alphabet_bound (d : Prepared) (rs : CNF Nat) (e : Entry) :
    let qs := schedule (board d) rs
    (ProductAlphabet.alphabet (qs ++ basis qs) e).length ≤ 2 * e.1.length := by
  intro qs
  have letters :
      ProductAlphabet.alphabet (qs ++ basis qs) e ⊆ ConsequenceClosure.signedNames e.1 := by
    rintro ⟨v,b⟩ hv
    exact ConsequenceClosure.signedNames_mem.mpr (alphabet_scope hv)
  have bound : (ProductAlphabet.alphabet (qs ++ basis qs) e).length ≤
      (ConsequenceClosure.signedNames e.1).length :=
    (List.nodup_dedup _).length_le_of_subset letters
  have length (ns : List Nat) : (ConsequenceClosure.signedNames ns).length = 2 * ns.length := by
    induction ns with
    | nil => rfl
    | cons v ns _ =>
      simp [ConsequenceClosure.signedNames,List.flatMap_cons,Nat.mul_succ,Nat.add_comm]
      omega
  simpa only [length] using bound

theorem basis_width {p : Phases} (shape : Implicate.Binary p) :
    let d := SharedProduct.prepare (Implicate.pair p)
    ∀ q ∈ basis (schedule (board d) d.2.2), q.2.length ≤ 3 := by
  intro d q hq
  have live : q.1 ∈ (Component.zones (short d)).map (ProductZone.slice d) := basis_entry hq
  have row := (mem_basis.mp hq).2
  obtain ⟨s,hs,equal⟩ := List.mem_map.mp live
  have occurs : q.2 ∈ formula (ProductZone.slice d s) := by
    rw [equal]
    exact row
  exact SharedProduct.short_width shape _ (ProductZone.mem_formula.mp occurs).1

theorem prepared_pool_count {p : Phases} (shape : Implicate.Binary p) :
    let d := SharedProduct.prepare (Implicate.pair p)
    let qs := schedule (board d) d.2.2
    let bs := qs ++ basis qs
    (ProductAlphabet.extend bs).length ≤ ((ProductAlphabet.entries bs).map (fun e =>
      let a := (ProductAlphabet.alphabet bs e).length
      1+a+a^2+a^3+a^4)).sum := by
  intro d qs bs
  have width : ∀ q ∈ bs, q.2.length ≤ 4 := by
    intro q hq
    exact (List.mem_append.mp hq).elim (ProductAlphabet.scheduled_width shape q)
      (fun h => (basis_width shape q h).trans (by decide))
  have bound := ProductAlphabet.extend_count bs
  rw [ProductAlphabet.overflow_eq_nil width] at bound
  simpa only [List.length_nil,Nat.zero_add,ProductPlan.alphabet_count] using bound

private theorem short_sat {p : Phases} (h : Implicate.Binary p) (sat : solvable p = true) :
    (short (SharedProduct.prepare (Implicate.pair p))).Satisfiable := by
  obtain ⟨a,yes⟩ := (ProductZone.solvable_exact h).mp sat
  exact ⟨a,((SharedProduct.prepare_eval h a).mp yes).1⟩

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then
    if solvable p then run (SharedProduct.prepare (Implicate.pair p)) else some true
  else none

theorem recognize_preserves {p : Phases} {b : Bool} (done : ProductAlphabet.recognize p = some b) :
    recognize p = some b := by
  by_cases small : Mixed.binary p = true
  · by_cases sat : solvable p = true
    · have shape := SharedProduct.context_binary ((Mixed.binary_spec p).mp small)
      simp only [ProductAlphabet.recognize,small,sat,ite_true] at done
      simp only [recognize,small,sat,ite_true]
      exact run_preserves shape done
    · simpa [recognize,ProductAlphabet.recognize,small,sat] using done
  · simp [ProductAlphabet.recognize,small] at done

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
      exact ProductAlphabet.recognize_exact (by
        rwa [ProductAlphabet.recognize,ite_eq_left small,ite_eq_right unsat])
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
      exact ProductAlphabet.summarize_exact (by
        rwa [ProductAlphabet.summarize,ite_eq_left small,ite_eq_right unsat])
  · contradiction

def refutationKey (f : CNF Nat) : Key := ((f.distinctVars,([],f)),[])

def refuteCNF (f : CNF Nat) : Option Bool := ProductPlan.reuse (enrich [refutationKey f]) (refutationKey f)

theorem refuteCNF_exact {f : CNF Nat} {b : Bool} (done : refuteCNF f = some b) :
    b = true ↔ ¬ f.Satisfiable := by
  have table : Certified (enrich [refutationKey f]) := by
    apply enrich_certified
    apply ProductPlan.solveKeys_correct
    intro q hq
    cases List.mem_singleton.mp hq
    simp [refutationKey]
  have result := ProductPlan.reuse_correct table done
  simpa [refutationKey,formula,ProductZone.Counter,CNF.Satisfiable] using result

theorem refuteCNF_of_derivation {f : CNF Nat}
    (proof : let q := refutationKey f
      let bs := basis [q]
      ProductAlphabet.Derives (ProductAlphabet.extend ([q] ++ bs)) (initial [q] bs) q) :
    refuteCNF f = some true :=
  ProductPlan.reuse_yes (ProductResolution.new_fact (ProductAlphabet.closure_iff_derives.mpr proof))
    (fun _ h => h)

theorem refuteCNF_iff_derivation (f : CNF Nat) :
    refuteCNF f = some true ↔
      let q := refutationKey f
      let bs := basis [q]
      ProductAlphabet.Derives (ProductAlphabet.extend ([q] ++ bs)) (initial [q] bs) q := by
  let q := refutationKey f
  let bs := basis [q]
  let u := ProductAlphabet.extend ([q] ++ bs)
  let ts := initial [q] bs
  constructor
  · intro answer
    have yes : (ProductResolution.addFacts u ts).any (ProductPlan.coversYes q) = true := by
      change ProductPlan.reuse (ProductResolution.addFacts u ts) q = some true at answer
      unfold ProductPlan.reuse at answer
      split at answer
      · assumption
      · split at answer <;> contradiction
    obtain ⟨⟨⟨e,r⟩,b⟩,live,flags⟩ := List.any_eq_true.mp yes
    simp only [ProductPlan.coversYes,Bool.and_eq_true,beq_iff_eq,ProductPlan.subsetCheck_exact] at flags
    obtain ⟨⟨same,bit⟩,included⟩ := flags
    have empty : r = [] := by
      cases r with
      | nil => rfl
      | cons x tail => exact (List.not_mem_nil (included List.mem_cons_self)).elim
    have used : (q,some true) ∈ ProductResolution.addFacts u ts := by
      have eq : (e,r) = q := Prod.ext same (empty.trans (show [] = q.2 from rfl))
      rwa [eq,bit] at live
    change ProductAlphabet.Derives u ts q
    apply ProductAlphabet.closure_iff_derives.mp
    rcases List.mem_append.mp used with direct | derived
    · apply ProductResolution.closure_contains_seed
      apply List.mem_filter.mpr
      refine ⟨?_,List.any_eq_true.mpr ⟨_,direct,?_⟩⟩
      · exact ProductAlphabet.contains_old _ (ProductResolution.in_candidates (List.mem_append_left _ List.mem_cons_self))
      · simp [ProductPlan.coversYes,(ProductPlan.subsetCheck_exact _ _).mpr (fun _ h => h)]
    · obtain ⟨p,hp,equal⟩ := List.mem_map.mp derived
      have eq : p = q := congrArg Prod.fst equal
      exact eq ▸ hp
  · exact refuteCNF_of_derivation

end CanonicalResidual.ProjectionWidth.ProductSeeds

#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.alphabet_bound
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.prepared_pool_count
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.recognize_preserves
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.summarize_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.refuteCNF_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.refuteCNF_of_derivation
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.refuteCNF_iff_derivation
