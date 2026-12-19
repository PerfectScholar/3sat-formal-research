import ResidualPhaseProductAlphabetDecision
import ResidualPhaseProductResolutionExamples

namespace CanonicalResidual.ProjectionWidth.ProductAlphabet

open Cslib.Logic.PL
open ProductZone (Entry formula chooseAnswer)
open ProductPlan (Table Certified)
open ProductResolution (closure seed passes subsumes)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private def guard : Literal Nat := (0,true)
private def guarded (x y : Literal Nat) : Clause Nat := [guard,x,y]

private def r₁ : Clause Nat := guarded (1,false) (2,true)
private def r₂ : Clause Nat := guarded (1,true) (2,false)
private def r₃ : Clause Nat := guarded (2,false) (3,true)
private def r₄ : Clause Nat := guarded (2,true) (3,false)
private def r₅ : Clause Nat := guarded (1,true) (3,true)
private def r₆ : Clause Nat := guarded (1,false) (3,false)

private def rows : CNF Nat := [r₁,r₂,r₃,r₄,r₅,r₆]
private def positiveTriple : Clause Nat := [(1,true),(2,true),(3,true)]
private def shortRows : CNF Nat := rows ++ [positiveTriple]
private def block : Entry := ([0,1,2,3],([],shortRows))
private def root : Key := (block,[guard])
private def middle : Key := (block,guarded (1,false) (3,true))
private def requests : List Key := root :: rows.map (fun r => (block,r))
private def facts : Table := (root,none) :: rows.map (fun r => ((block,r),some true))
private def restricted : List Key := ProductResolution.candidates requests

private theorem row_in_formula {r : Clause Nat} (used : r ∈ rows) : r ∈ formula block := by
  change r ∈ rows ++ [positiveTriple]
  exact List.mem_append_left _ used

private theorem facts_certified : Certified facts := by
  intro q b h
  rcases List.mem_cons.mp h with impossible | on
  · cases impossible
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp on
    have candidate : (block,r) = q := congrArg Prod.fst eq
    have answer : true = b := Option.some.inj (congrArg Prod.snd eq)
    subst q
    subst b
    refine ⟨fun _ ⟨a,model,bad⟩ => ?_,fun _ => rfl⟩
    have satisfied := (CNF.eval_eq_true_iff ..).mp model r (row_in_formula hr)
    exact Bool.false_ne_true (bad.symm.trans satisfied)

private theorem fixed_restricted : passes restricted (seed restricted facts) = seed restricted facts := by
  decide +kernel

private theorem no_restricted_root : root ∉ closure restricted facts := by
  unfold ProductResolution.closure ProductResolution.saturate
  rw [Function.iterate_fixed fixed_restricted]
  decide +kernel

private theorem learn_old {u : List Key} (contains : restricted ⊆ u)
    {r : Clause Nat} (hr : r ∈ rows) : (block,r) ∈ closure u facts := by
  apply ProductResolution.closure_contains_seed
  apply List.mem_filter.mpr
  constructor
  · apply contains
    apply ProductResolution.in_candidates
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem hr)
  · apply List.any_eq_true.mpr
    have inFacts : ((block,r),some true) ∈ facts := List.mem_cons_of_mem _ (List.mem_map_of_mem hr)
    exact ⟨_,inFacts,by simp [ProductPlan.coversYes,(ProductPlan.subsetCheck_exact _ _).mpr (fun _ h => h)]⟩

private theorem from_middle {u : List Key} (contains : restricted ⊆ u) (extra : middle ∈ u) :
    root ∈ closure u facts := by
  have learned : middle ∈ closure u facts :=
    follows_resolve (v := 2) (p₀ := (block,r₃)) (p₁ := (block,r₁))
      extra (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (learn_old contains (by decide +kernel)) (learn_old contains (by decide +kernel))
  have zTrue : (block,[guard,(3,true)]) ∈ closure u facts :=
    follows_resolve (v := 1) (p₀ := middle) (p₁ := (block,r₅))
      (contains (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      learned (learn_old contains (by decide +kernel))
  have xFalse : (block,[guard,(1,false)]) ∈ closure u facts :=
    follows_resolve (v := 3) (p₀ := (block,r₆)) (p₁ := (block,[guard,(3,true)]))
      (contains (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (learn_old contains (by decide +kernel)) zTrue
  have yTrue : (block,[guard,(2,true)]) ∈ closure u facts :=
    follows_resolve (v := 3) (p₀ := (block,r₄)) (p₁ := (block,[guard,(3,true)]))
      (contains (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (learn_old contains (by decide +kernel)) zTrue
  have xTrue : (block,[guard,(1,true)]) ∈ closure u facts :=
    follows_resolve (v := 2) (p₀ := (block,r₂)) (p₁ := (block,[guard,(2,true)]))
      (contains (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (learn_old contains (by decide +kernel)) yTrue
  exact follows_resolve (v := 1) (p₀ := (block,[guard,(1,false)])) (p₁ := (block,[guard,(1,true)]))
    (contains (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) xFalse xTrue

private theorem extended_root : root ∈ closure (extend requests) facts := by
  apply from_middle (contains_old requests)
  apply in_extend (mem_entries.mpr ⟨root,List.mem_cons_self,rfl⟩) (by decide +kernel)
  intro l hl
  change l ∈ [guard,(1,false),(3,true)] at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem exactly_one_missing_intermediate_suffices :
    Certified facts ∧ middle ∉ restricted ∧ root ∉ closure restricted facts ∧
      root ∈ closure (middle::restricted) facts ∧ root ∈ closure (extend requests) facts := by
  exact ⟨facts_certified,by decide +kernel,no_restricted_root,
    from_middle (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self,extended_root⟩

theorem same_evidence_changes_answer :
    ProductPlan.reuse (ProductResolution.addFacts restricted facts) root = none ∧
      ProductPlan.reuse (ProductResolution.addFacts (extend requests) facts) root = some true := by
  constructor
  · unfold ProductResolution.addFacts ProductResolution.closure ProductResolution.saturate
    rw [Function.iterate_fixed fixed_restricted]
    decide +kernel
  · exact ProductPlan.reuse_yes (ProductResolution.new_fact extended_root) (fun _ h => h)

private def missing : Table :=
  (root,none) :: [r₁,r₂,r₃,r₄,r₅].map (fun r => ((block,r),some true))

theorem missing_evidence_blocks_every_candidate_pool (u : List Key) : root ∉ closure u missing := by
  let a : Entry → Nat → Bool := fun _ v => v != 0
  have conditions : missing.all (fun pair => (pair.2 != some true) || pair.1.2.eval (a pair.1.1)) = true :=
    by decide +kernel
  have initial (q : Key) (hit : (q,some true) ∈ missing) : q.2.eval (a q.1) = true := by
    have h := List.all_eq_true.mp conditions _ hit
    simpa only [bne_self_eq_false,Bool.false_or] using h
  intro found
  have success := learned_from_evidence a initial root found
  exact Bool.false_ne_true success

private theorem direct_leaf {r : Clause Nat} (used : r ∈ rows) :
    ProductPlan.trial (block,r) = some true := by
  let q : SharedProduct.Check := (block.2,r)
  have shape := SharedProduct.pinned_binary (q := q) (by simp [q,block])
  have overlap : ∀ t ∈ shortRows, t.length ≤ 3 ∧ ∃ l ∈ r, ∃ m ∈ t, l.1 = m.1 := by
    intro t ht
    have scope : rows.all (fun r => shortRows.all (fun t =>
        decide (t.length ≤ 3) && r.any (fun l => t.any (fun m => l.1 == m.1)))) = true := by decide +kernel
    have h := List.all_eq_true.mp (List.all_eq_true.mp scope r used) t ht
    obtain ⟨wide,inBoth⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨l,hl,one⟩ := List.any_eq_true.mp inBoth
    obtain ⟨m,hm,atSame⟩ := List.any_eq_true.mp one
    exact ⟨of_decide_eq_true wide,l,hl,m,hm,beq_iff_eq.mp atSame⟩
  have binary : SharedProduct.binary (SharedProduct.query q) = true := by
    apply (SharedProduct.binary_spec _).mpr
    intro s hs
    change s ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) shortRows at hs
    rcases List.mem_append.mp hs with prior | fresh
    · exact shape s prior
    · obtain ⟨t,ht,hs⟩ := List.mem_flatMap.mp fresh
      obtain ⟨width,l,hl,m,hm,same⟩ := overlap t ht
      refine ProductResolution.width_of_forced_literal shape width hm (b := ((!l.2) == m.2)) ?_ s hs
      intro a ha
      have hp : (AffineCertificate.assumptions r).eval a = true := by
        simpa [SharedProduct.pinned,q,block] using ha
      have failed := Unate.clause_failed.mp ((SharedProduct.assumptions_exact r a).mp hp) l hl
      have value : a l.1 = !l.2 := by
        have checked := Unate.false_sign failed
        rw [checked,Bool.not_not]
      simp only [Literal.eval,← same,value]
  obtain ⟨v,result⟩ := Option.isSome_iff_exists.mp (SharedProduct.probe_total (q := q) (.inr binary))
  have yes : v = true := (SharedProduct.probe_exact (by simp [q,block]) result).mpr (fun a model =>
    (CNF.eval_eq_true_iff ..).mp model r (row_in_formula used))
  exact yes ▸ result

private def lift (r : Clause Nat) : Clause Nat := r ++ [(4,true)]
private def targets : CNF Nat := ([guard,(4,true),(5,true),(6,true)]) :: rows.map lift
private def prepared : SharedProduct.Prepared := ([],shortRows,targets)

private theorem board_eq : ProductZone.board prepared = [block] := by
  let f := SharedProduct.short prepared
  let z := Component.zone f (Component.links f)
  have names : f.distinctVars = [0,1,2,3] := by decide +kernel
  have rootUsed : 0 ∈ f.distinctVars := by decide +kernel
  have allLive (v : Nat) (hv : v ∈ f.distinctVars) : v ∈ z 0 := by
    rw [names] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Component.zone_seed rootUsed
    · exact Component.zone_holds_row (f := f) (u := 0) (l := guard) (m := (1,false))
        (r := r₁) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed rootUsed)
    · exact Component.zone_holds_row (f := f) (u := 0) (l := guard) (m := (2,true))
        (r := r₁) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed rootUsed)
    · exact Component.zone_holds_row (f := f) (u := 0) (l := guard) (m := (3,true))
        (r := r₃) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed rootUsed)
  have all : z 0 = f.distinctVars := by
    unfold z Component.zone
    exact List.filter_eq_self.mpr (fun v hv => (List.mem_filter.mp (allLive v hv)).2)
  have same : f.distinctVars.map z = f.distinctVars.map (fun _ => f.distinctVars) := by
    apply List.map_congr_left
    intro v hv
    exact (Component.zone_eq_on_overlap (Component.zone_seed hv) (allLive v hv)).trans all
  change (f.distinctVars.map z).dedup.map (ProductZone.slice prepared) = [block]
  rw [same,names]
  decide +kernel

private theorem facts_are_direct : ProductPlan.solveKeys (ProductPlan.schedule [block] targets) = facts := by
  have plan : ProductPlan.schedule [block] targets = requests := by decide +kernel
  have unknown : ProductPlan.trial root = none :=
    ProductResolution.untouched_positive_triple_keeps_probe_unknown shortRows (by decide +kernel)
  rw [plan,requests,ProductPlan.solveKeys,List.map_cons,unknown,facts,List.map_map]
  apply congrArg (List.cons (root,none))
  exact List.map_congr_left (fun r hr => by rw [Function.comp_apply,direct_leaf hr])

private theorem via_table (ts : Table) (r : Clause Nat) (q : Key)
    (good : Unate.consistent r = true) (one : ProductPlan.requests [block] r = [q]) :
    ProductPlan.probe ([block],ts) r = ProductPlan.reuse ts q := by
  unfold ProductPlan.probe ProductPlan.answers
  rw [ite_eq_left good]
  change chooseAnswer true ((ProductPlan.requests [block] r).map (ProductPlan.reuse ts)) = _
  rw [one,List.map_cons,List.map_nil]
  cases ProductPlan.reuse ts q with
  | none => rfl
  | some b => cases b <;> rfl

theorem prepared_gap_is_closed :
    (SharedProduct.short prepared).Satisfiable ∧ ProductResolution.run prepared = none ∧
      run prepared = some true := by
  let old := ProductResolution.addFacts restricted facts
  let next := ProductResolution.addFacts (extend requests) facts
  have plan : ProductPlan.schedule [block] targets = requests := by decide +kernel
  have oldStage : ProductResolution.stage [block] targets = ([block],old) := by
    unfold ProductResolution.stage ProductResolution.enrich
    rw [facts_are_direct,plan]
    rfl
  have newStage : stage [block] targets = ([block],next) := by
    unfold stage enrich
    rw [facts_are_direct,plan]
  have rootResult (ts : Table) :
      ProductPlan.probe ([block],ts) [guard,(4,true),(5,true),(6,true)] = ProductPlan.reuse ts root :=
    via_table _ _ _ (by decide +kernel) (by decide +kernel)
  have each {r : Clause Nat} (used : r ∈ rows) {ts : Table}
      (keep : ((block,r),some true) ∈ ts) : ProductPlan.probe ([block],ts) (lift r) = some true := by
    have shape : rows.all (fun s => Unate.consistent (lift s) &&
        ProductPlan.requests [block] (lift s) == [(block,s)]) = true := by decide +kernel
    have data := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape r used)
    exact (via_table _ _ _ data.1 (beq_iff_eq.mp data.2)).trans (ProductPlan.reuse_yes keep (fun _ h => h))
  have leaves (ts : Table) (keep : facts ⊆ ts) :
      (rows.map lift).map (ProductPlan.probe ([block],ts)) = rows.map (fun _ => some true) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    exact each hr (keep (List.mem_cons_of_mem _ (List.mem_map_of_mem hr)))
  refine ⟨⟨fun _ => true,by decide +kernel⟩,?_,?_⟩
  · unfold ProductResolution.run
    rw [board_eq]
    change ProductPlan.classify (ProductResolution.stage [block] targets) targets = _
    rw [oldStage,ProductPlan.classify,targets,List.map_cons,rootResult,same_evidence_changes_answer.1,
      leaves old (fun _ h => List.mem_append_left _ h)]
    rfl
  · unfold run
    rw [board_eq]
    change ProductPlan.classify (stage [block] targets) targets = _
    rw [newStage,ProductPlan.classify,targets,List.map_cons,rootResult,same_evidence_changes_answer.2,
      leaves next (fun _ h => List.mem_append_left _ h)]
    rfl

end CanonicalResidual.ProjectionWidth.ProductAlphabet

#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.exactly_one_missing_intermediate_suffices
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.same_evidence_changes_answer
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.missing_evidence_blocks_every_candidate_pool
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.prepared_gap_is_closed
