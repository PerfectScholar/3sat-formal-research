import ResidualPhaseProductSeedsDecision
import ResidualPhaseProductResolutionExamples

namespace CanonicalResidual.ProjectionWidth.ProductSeeds

open Cslib.Logic.PL
open ProductZone (Entry formula chooseAnswer)
open ProductPlan (Table)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private def guard : Literal Nat := (0,true)
private def c₁ : Clause Nat := [guard,(2,true),(3,true)]
private def c₂ : Clause Nat := [guard,(2,true),(3,false)]
private def c₃ : Clause Nat := [guard,(2,false),(3,true)]
private def c₄ : Clause Nat := [guard,(2,false),(3,false)]
private def triple : Clause Nat := [(1,true),(2,true),(3,true)]
private def shortRows : CNF Nat := [c₁,c₂,c₃,c₄,triple]

private theorem subrow_candidate {qs : List Key} {e : Entry}
    (active : e ∈ ProductAlphabet.entries qs) {r s : Clause Nat}
    (row : s ∈ formula e) (width : r.length ≤ 4) (sub : r ⊆ s) :
    (e,r) ∈ ProductAlphabet.extend (qs ++ basis qs) := by
  obtain ⟨k,hk,ke⟩ := ProductAlphabet.mem_entries.mp active
  apply ProductAlphabet.in_extend (ProductAlphabet.mem_entries.mpr ⟨k,List.mem_append_left _ hk,ke⟩) width
  intro l hl
  have fact : (e,s) ∈ basis qs := mem_basis.mpr ⟨active,row⟩
  exact ProductAlphabet.mem_alphabet.mpr ⟨(e,s),List.mem_append_right _ fact,rfl,sub hl⟩

private theorem learn_guard {qs : List Key} {e : Entry}
    (active : e ∈ ProductAlphabet.entries qs) (x : 2 ∈ e.1) (y : 3 ∈ e.1)
    (h₁ : c₁ ∈ formula e) (h₂ : c₂ ∈ formula e) (h₃ : c₃ ∈ formula e) (h₄ : c₄ ∈ formula e) :
    (e,[guard]) ∈ ProductResolution.closure (ProductAlphabet.extend (qs ++ basis qs)) (initial qs (basis qs)) := by
  let u := ProductAlphabet.extend (qs ++ basis qs)
  let t := initial qs (basis qs)
  have yes₁ : (e,c₁) ∈ ProductResolution.closure u t := supplied_clause_learned (mem_basis.mpr ⟨active,h₁⟩)
  have yes₂ : (e,c₂) ∈ ProductResolution.closure u t := supplied_clause_learned (mem_basis.mpr ⟨active,h₂⟩)
  have yes₃ : (e,c₃) ∈ ProductResolution.closure u t := supplied_clause_learned (mem_basis.mpr ⟨active,h₃⟩)
  have yes₄ : (e,c₄) ∈ ProductResolution.closure u t := supplied_clause_learned (mem_basis.mpr ⟨active,h₄⟩)
  have pos : (e,[guard,(2,true)]) ∈ ProductResolution.closure u t := by
    apply ProductAlphabet.follows_resolve (v := 3) (p₀ := (e,c₂)) (p₁ := (e,c₁))
      (subrow_candidate active h₁ (by decide) (by simp [c₁,List.cons_subset])) y _ _ yes₂ yes₁
    all_goals simp [ProductResolution.subsumes,c₁,c₂,guard,ProductPlan.subsetCheck]
  have neg : (e,[guard,(2,false)]) ∈ ProductResolution.closure u t := by
    apply ProductAlphabet.follows_resolve (v := 3) (p₀ := (e,c₄)) (p₁ := (e,c₃))
      (subrow_candidate active h₃ (by decide) (by simp [c₃,List.cons_subset])) y _ _ yes₄ yes₃
    all_goals simp [ProductResolution.subsumes,c₃,c₄,guard,ProductPlan.subsetCheck]
  apply ProductAlphabet.follows_resolve (v := 2) (p₀ := (e,[guard,(2,false)]))
    (p₁ := (e,[guard,(2,true)]))
    (subrow_candidate active h₁ (by decide) (by simp [c₁,List.cons_subset])) x _ _ neg pos
  all_goals simp [ProductResolution.subsumes,guard,ProductPlan.subsetCheck]

private def e : Entry := ([0,2,3,1],([],shortRows))
private def target : Clause Nat := [guard,(4,true),(5,true),(6,true)]
private def prepared : SharedProduct.Prepared := ([],shortRows,[target])
private def ask : Key := (e,[guard])

private theorem board_eq : ProductZone.board prepared = [e] := by
  let f := SharedProduct.short prepared
  let z := Component.zone f (Component.links f)
  have names : f.distinctVars = [0,2,3,1] := by decide +kernel
  have home : 0 ∈ f.distinctVars := by decide +kernel
  have x : 2 ∈ z 0 :=
    Component.zone_holds_row (f := f) (u := 0) (l := guard) (m := (2,true)) (r := c₁)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed home)
  have y : 3 ∈ z 0 :=
    Component.zone_holds_row (f := f) (u := 0) (l := guard) (m := (3,true)) (r := c₁)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed home)
  have extra : 1 ∈ z 0 :=
    Component.zone_holds_row (f := f) (u := 0) (l := (2,true)) (m := (1,true)) (r := triple)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) x
  have each (v : Nat) (hv : v ∈ f.distinctVars) : v ∈ z 0 := by
    rw [names] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Component.zone_seed home
    · exact x
    · exact y
    · exact extra
  have all : z 0 = f.distinctVars := by
    unfold z Component.zone
    exact List.filter_eq_self.mpr (fun v hv => (List.mem_filter.mp (each v hv)).2)
  have same : f.distinctVars.map z = f.distinctVars.map (fun _ => f.distinctVars) := by
    apply List.map_congr_left
    intro v hv
    exact (Component.zone_eq_on_overlap (Component.zone_seed hv) (each v hv)).trans all
  change (f.distinctVars.map z).dedup.map (ProductZone.slice prepared) = [e]
  rw [same,names]
  decide +kernel

private theorem lowered (ts : Table) :
    ProductPlan.probe ([e],ts) target = ProductPlan.reuse ts ask := by
  have gate : Unate.consistent target = true := by decide +kernel
  have req : ProductPlan.requests [e] target = [ask] := by decide +kernel
  unfold ProductPlan.probe ProductPlan.answers
  rw [ite_eq_left gate]
  change chooseAnswer true ((ProductPlan.requests [e] target).map (ProductPlan.reuse ts)) = _
  rw [req,List.map_cons,List.map_nil]
  cases ProductPlan.reuse ts ask with
  | none => rfl
  | some b => cases b <;> rfl

theorem no_definite_direct_probe_but_source_rows_decide :
    (SharedProduct.short prepared).Satisfiable ∧ ProductPlan.trial ask = none ∧
      ProductAlphabet.run prepared = none ∧ run prepared = some true := by
  have directions : ProductPlan.schedule [e] [target] = [ask] := by decide +kernel
  have unknown : ProductPlan.trial ask = none :=
    ProductResolution.untouched_positive_triple_keeps_probe_unknown shortRows (by decide +kernel)
  have old : ProductPlan.reuse (ProductAlphabet.enrich [ask]) ask = none := by
    have table : ProductPlan.solveKeys [ask] = [(ask,none)] := by simp [ProductPlan.solveKeys,unknown]
    have noSeed : ProductResolution.seed (ProductAlphabet.extend [ask]) [(ask,none)] = [] := by
      simp [ProductResolution.seed,ProductPlan.coversYes]
    unfold ProductAlphabet.enrich ProductResolution.addFacts
    rw [table,ProductAlphabet.no_new_seed noSeed]
    decide +kernel
  have now : ProductPlan.reuse (enrich [ask]) ask = some true := by
    have active : e ∈ ProductAlphabet.entries [ask] := by decide +kernel
    apply ProductPlan.reuse_yes _ (fun _ h => h)
    apply ProductResolution.new_fact
    exact learn_guard active (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨fun _ => true,by decide +kernel⟩,unknown,?_,?_⟩
  · unfold ProductAlphabet.run ProductAlphabet.stage
    rw [board_eq]
    change ProductPlan.classify ([e],ProductAlphabet.enrich (ProductPlan.schedule [e] [target])) [target] = _
    rw [directions,ProductPlan.classify,List.map_cons,List.map_nil,lowered,old]
    rfl
  · unfold run stage
    rw [board_eq]
    change ProductPlan.classify ([e],enrich (ProductPlan.schedule [e] [target])) [target] = _
    rw [directions,ProductPlan.classify,List.map_cons,List.map_nil,lowered,now]
    rfl

private def contradictionCNF : CNF Nat := shortRows ++ [[(0,false)]]

theorem refutation_of_ternary_formula :
    refuteCNF contradictionCNF = some true ∧ ¬ contradictionCNF.Satisfiable := by
  let q := refutationKey contradictionCNF
  let f := q.1
  have active : f ∈ ProductAlphabet.entries [q] := ProductAlphabet.mem_entries.mpr ⟨q,List.mem_cons_self,rfl⟩
  have step : (f,[guard]) ∈ ProductResolution.closure
      (ProductAlphabet.extend ([q] ++ basis [q])) (initial [q] (basis [q])) :=
    learn_guard active (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have denial : (f,[(0,false)]) ∈ ProductResolution.closure
      (ProductAlphabet.extend ([q] ++ basis [q])) (initial [q] (basis [q])) :=
    supplied_clause_learned (mem_basis.mpr ⟨active,by decide +kernel⟩)
  have closes : q ∈ ProductResolution.closure
      (ProductAlphabet.extend ([q] ++ basis [q])) (initial [q] (basis [q])) := by
    change (f,[]) ∈ _
    exact ProductAlphabet.follows_resolve (v := 0) (p₀ := (f,[(0,false)])) (p₁ := (f,[guard]))
      (ProductAlphabet.contains_old _ (ProductResolution.in_candidates (List.mem_append_left _ List.mem_cons_self)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) denial step
  have answer := refuteCNF_of_derivation (f := contradictionCNF) (ProductAlphabet.closure_iff_derives.mp closes)
  exact ⟨answer,(refuteCNF_exact answer).mp rfl⟩

end CanonicalResidual.ProjectionWidth.ProductSeeds

#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.no_definite_direct_probe_but_source_rows_decide
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.refutation_of_ternary_formula
