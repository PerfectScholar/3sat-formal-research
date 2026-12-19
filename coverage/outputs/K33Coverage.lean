import ResidualTransversalClassRelaxation
import ResidualPhaseChoiceHellyFixture
import ResidualSemanticSupportChoiceLearningNative
import ResidualSemanticSupportChoiceRelaxationNative

namespace CanonicalResidual.Coverage.K33

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open BinaryAffine (Lit blocked boundary binaryCore)

open ConsequenceClosure (shortWords mem_shortWords)

set_option maxRecDepth 2200
set_option maxHeartbeats 200000

def core : CNF Nat :=
  (List.range 3).flatMap fun i =>
    (List.range 3).flatMap fun j => ChoiceHelly.forbidColors i (3+j) false

def rows : CNF Nat := (List.range 6).map ChoiceHelly.row

def formula : CNF Nat := core ++ rows

def palette : List Lit := (List.range 18).map (·,true)

private def negPair (r : Clause Nat) : Bool :=
  match r with
  | [(_,false),(_,false)] => true
  | _ => false

private theorem negPair_spec {r : Clause Nat} (h : negPair r = true) :
    ∃ u v : Nat, r = [(u,false),(v,false)] := by
  rcases r with _ | ⟨⟨u,a⟩,_ | ⟨⟨v,b⟩,_ | ⟨l,tail⟩⟩⟩
  · contradiction
  · cases a <;> contradiction
  · cases a <;> cases b <;> first | exact ⟨u,v,rfl⟩ | contradiction
  · cases a <;> cases b <;> contradiction

theorem core_eq : binaryCore formula = core := by decide +kernel
theorem rows_eq : ChoicePath.remaining formula = rows := by decide +kernel

private theorem scope : ChoiceLeaf.Within palette rows := by
  have check : rows.all (fun r => r.all palette.contains) = true := by decide +kernel
  exact fun r hr l hl => List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check r hr) l hl)

private def table : CNF Nat := (BinaryAffine.setup formula).2

private theorem table_eq : table = (BinaryAffine.setup formula).2 := by unfold table; exact Eq.refl ((BinaryAffine.setup formula).2)

attribute [irreducible] table

private theorem setup_view (f : CNF Nat) :
    (BinaryAffine.setup f).2 = BinaryAffine.summary (binaryCore f) (boundary f) := rfl

private theorem ctx_eq : ChoiceLearning.context formula = (table,rows) := by
  rw [ChoiceLearning.context, ← table_eq, rows_eq]

private theorem agrees (pins : List Lit) (covered : pins ⊆ palette) :
    blocked table pins = blocked core pins := by
  have audit : core.all negPair = true := by decide +kernel
  have visible : palette.all (fun l => (boundary formula).contains (Unate.flip l)) = true := by decide +kernel
  have pos : palette.all Prod.snd = true := by decide +kernel
  rw [table_eq, setup_view]
  rw [core_eq]
  exact ChoiceLeaf.negative_pairs_blocked
    (fun r hr => negPair_spec (List.all_eq_true.mp audit r hr))
    (fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp visible l (covered hl)))
    (fun l hl => List.all_eq_true.mp pos l (covered hl))

theorem raw_stuck : ChoiceHelly.run core rows = none := by decide +native

private theorem table_stuck : ChoiceHelly.run table rows = none :=
  (ChoiceHelly.run_congr scope (fun pins _ => agrees pins)).trans raw_stuck

theorem actual_stuck : ChoiceHelly.attempt formula = none := by
  simpa only [ChoiceHelly.attempt, ← table_eq, rows_eq] using table_stuck

def graph : Instance Vertex :=
  ((List.range 6).map fun r => (List.range 3).map (r, ·),
   (List.range 3).flatMap fun i =>
     (List.range 3).flatMap fun c => (List.range 3).map fun j => ((i,c),(3+j,c)))

theorem counts : graph.1.length = 6 ∧ graph.2.length = 27 := by decide +kernel

theorem no_degree_two : ¬ TwoNeighbors graph := by
  intro h
  obtain ⟨ns,sz,cover⟩ := h (0,0)
  have inc : ([(3,0),(4,0),(5,0)] : List Vertex) ⊆ ns := by
    intro v hv
    apply cover
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> unfold Adjacent <;> decide +kernel
  have nd : ([(3,0),(4,0),(5,0)] : List Vertex).Nodup := by decide +kernel
  have n := List.Nodup.length_le_of_subset nd inc
  simp at n
  omega

theorem no_shape (labels : ClassRelaxation.Labels) :
    ¬ ClassRelaxation.Shape (graph,labels) := fun h => no_degree_two h.bounded.degree



private def sample (target : Clause Nat) (lmask rmask : Nat) (v : Nat) : Bool :=
  let mask := if v / 9 = 0 then lmask else rmask
  let free := fun l : Lit => mask.testBit (l.1 % 3) && !(target.contains l)
  let first := (ChoiceHelly.row (v / 3)).find? free
  target.contains (v,false) || (first == some (v,true))

private def shortCases (r : Clause Nat) : Bool :=
  (r.any fun l => r.contains (Unate.flip l)) || blocked core (r.map Unate.flip) ||
  (List.range 8).any fun lm => (List.range 8).any fun rm =>
    let a := sample r lm rm
    formula.eval a && !(r.eval a)

private theorem short_audit : (shortWords (boundary formula) 2).all shortCases = true := by
  decide +native

theorem short_extension {r : Clause Nat} (small : r.length ≤ 2) (near : r ⊆ boundary formula)
    (novel : ∃ a, (binaryCore formula).eval a = true ∧ r.eval a = false) :
    ∃ a, formula.eval a = true ∧ r.eval a = false := by
  have h := List.all_eq_true.mp short_audit r (mem_shortWords.mpr ⟨small,near⟩)
  simp only [shortCases, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨a,model,no⟩ := novel
  have fail := (BinaryAffine.pins_miss r a).mpr no
  rcases h with (clash | hit) | ⟨lm,_,rm,_,hm,hn⟩
  · obtain ⟨l,hl,hflip⟩ := clash
    have h₁ := fail (Unate.flip l) (List.mem_map_of_mem hl)
    have h₂ := fail (Unate.flip (Unate.flip l)) (List.mem_map_of_mem (List.contains_iff_mem.mp hflip))
    rcases l with ⟨v,b⟩
    cases b <;> simp_all [Unate.flip]
  · rw [core_eq] at model
    obtain ⟨q,hq,kill⟩ := List.any_eq_true.mp hit
    have fits : BoundaryStates.Fits a (q.map Unate.flip) := by
      intro l hl
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
      exact fail _ (List.contains_iff_mem.mp (List.all_eq_true.mp kill k hk))
    have bad := (BinaryAffine.pins_miss q a).mp fits
    rw [(CNF.eval_eq_true_iff ..).mp model q hq] at bad
    contradiction
  · exact ⟨sample r lm rm,hm,hn⟩

theorem no_pair_learning : PairLearning.fresh formula = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨small,near,novel,p,hp,q,hq,rule⟩ := PairLearning.fresh_exact.mp used
  obtain ⟨a,model,no⟩ := short_extension small near novel
  have each := (CNF.eval_eq_true_iff ..).mp model
  have base : (binaryCore formula).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    fun r hr => each r (List.mem_filter.mp hr).1
  exact Bool.false_ne_true (no.symm.trans (rule a base (each p hp) (each q hq)))

private theorem choice_fresh_of_extension {f : CNF Nat}
    (ext : ∀ r : Clause Nat, r.length ≤ 2 → r ⊆ boundary f →
      (∃ a, (binaryCore f).eval a = true ∧ r.eval a = false) →
      ∃ a, f.eval a = true ∧ r.eval a = false) : ChoiceLearning.fresh f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨small,near,novel,hit⟩ := ChoiceLearning.fresh_spec.mp used
  have closed : ∀ l ∈ r.map Unate.flip, Unate.flip l ∈ boundary f := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    rw [BinaryAffine.flip_involutive]
    exact near ht
  have live := (ChoicePath.unblocked_iff (BinaryAffine.binaryCore_width f) closed).mp novel
  obtain ⟨a,model,fit⟩ := live
  exact ((ChoiceLearning.refute_exact near hit).mp rfl)
    (ext r small near ⟨a,model,(BinaryAffine.pins_miss r a).mp fit⟩)

theorem no_choice_learning : ChoiceLearning.fresh formula = [] :=
  choice_fresh_of_extension (fun _ => short_extension)

theorem no_unary_step : FloodClosure.advance 1 formula = formula := by decide +native

theorem no_signed_guards : SignedLearning.fresh 1 formula = [] := by decide +native

theorem no_signed_shrink : ¬ (SignedLearning.signed 1 formula).numVars < formula.numVars := by
  decide +native


private theorem core_few_true (a : Nat → Bool) (few : ∀ u v, a u = true → a v = true → u = v) :
    (binaryCore formula).eval a = true := by
  rw [core_eq, CNF.eval_eq_true_iff]
  have audit : core.all (fun r => match r with
      | [(u,false),(v,false)] => u != v
      | _ => false) = true := by decide +kernel
  intro r hr
  obtain ⟨u,v,rfl⟩ := negPair_spec (List.all_eq_true.mp (by decide +kernel : core.all negPair = true) r hr)
  have different : u ≠ v := bne_iff_ne.mp (List.all_eq_true.mp audit _ hr)
  cases hu : a u <;> cases hv : a v <;> simp [Clause.eval_cons,Literal.eval,hu,hv]
  exact (different (few u v hu hv)).elim

theorem no_binary_edges : BinaryQuotient.edges formula = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e present
  obtain ⟨listed,apart⟩ := List.mem_filter.mp present
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp listed
  let p := BinaryQuotient.background formula
  let v := (CommonQuotient.choose p u).1
  let bit := (CommonQuotient.choose p u).2
  have different : u ≠ v := bne_iff_ne.mp apart
  have width := BinaryAffine.binaryCore_width formula
  have shape : Implicate.Binary p := ⟨width,width⟩
  have eqn := (CommonQuotient.key_exact shape u v bit).mp (CommonQuotient.choose_valid shape hu).2
  have zero := eqn (fun _ => false) (Or.inl (core_few_true _ (by simp)))
  have one := eqn (fun x => x == u) (Or.inl (core_few_true _ (by simp)))
  change false = SignedPropagationSubstitution.signedValue false bit at zero
  change (u == u) = SignedPropagationSubstitution.signedValue (v == u) bit at one
  have fv : (v == u) = false := by simp [Ne.symm different]
  rw [fv] at one
  cases h : bit
  · simp only [h,beq_self_eq_true] at one
    exact Bool.noConfusion one
  · simp only [h] at zero
    exact Bool.noConfusion zero

theorem distinct_rows : formula.Nodup := by decide +kernel

theorem initial_id : SignedLearning.initial 1 formula = formula := by
  have stable : ∀ n, (FloodClosure.advance 1)^[n] formula = formula := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,no_unary_step]
  have dedup := List.dedup_eq_self.mpr distinct_rows
  simp only [SignedLearning.initial,SignedLearning.unary,dedup,FloodClosure.saturate,stable]

theorem fixed_step : ChoiceLearning.advance 1 formula = formula := by
  have unary : SignedLearning.unary 1 formula = formula := by
    simpa only [SignedLearning.initial,List.dedup_eq_self.mpr distinct_rows] using initial_id
  have signed : SignedLearning.advance 1 formula = formula := by
    simp [SignedLearning.advance,unary,no_signed_shrink,no_signed_guards]
  have quot : BinaryQuotient.advance 1 formula = formula := by
    simp [BinaryQuotient.advance,no_binary_edges,signed]
  exact (ChoiceLearning.fixed_characterization 1 formula).mpr
    ⟨(PairLearning.fixed_characterization 1 formula).mpr ⟨quot,no_pair_learning⟩, no_choice_learning⟩

theorem saturated_id : ChoiceLearning.saturate 1 formula = formula := by
  have stable : ∀ n, (ChoiceLearning.advance 1)^[n] formula = formula := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,fixed_step]
  simp only [ChoiceLearning.saturate,initial_id,stable]

theorem normalized_id : ChoiceLearning.prepareThree 1 formula = formula := by
  have audit : PairLearning.widthCheck formula = true := by decide +kernel
  simp [ChoiceLearning.prepareThree,audit,saturated_id]

private theorem empty_unblocked : blocked table [] = false :=
  (agrees [] (List.nil_subset _)).trans (by decide +kernel)

private theorem empty_trim : PinnedChoices.trim table [] rows = rows := by
  unfold PinnedChoices.trim
  conv_rhs => rw [← List.map_id rows]
  apply List.map_congr_left
  intro r hr
  apply List.filter_eq_self.mpr
  intro l hl
  change (!blocked table [l]) = true
  rw [agrees [l] (by simpa [List.subset_def] using scope r hr hl)]
  have audit : palette.all (fun x => !blocked core [x]) = true := by decide +kernel
  exact List.all_eq_true.mp audit l (scope r hr hl)

private theorem solve_view (k : Nat) (f : CNF Nat) :
    ChoiceLearning.solve k f =
      (PinnedChoices.run (ChoiceLearning.context (ChoiceLearning.saturate k f)).1 []
        (ChoiceLearning.context (ChoiceLearning.saturate k f)).2).map (! ·) := rfl

theorem normalized_undecided : ChoiceLearning.solve 1 formula = none := by
  simp only [solve_view,saturated_id,ctx_eq,PinnedChoices.run,empty_unblocked,
    Bool.false_eq_true,ite_false,empty_trim,table_stuck,Option.map_none]

private theorem options_scope (x : ChoicePair.Choice) (hx : x ∈ ChoicePair.options rows.zipIdx) :
    x.2 ∈ palette := by
  obtain ⟨d,hd,fromRow⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp fromRow
  have seen := List.mem_map_of_mem (f := Prod.fst) hd
  rw [List.zipIdx_map_fst] at seen
  exact scope d.1 seen hl

private theorem comp_agrees {x y : ChoicePair.Choice}
    (hx : x ∈ ChoicePair.options rows.zipIdx) (hy : y ∈ ChoicePair.options rows.zipIdx) :
    ChoicePath.compatible table x.2 y.2 = ChoicePath.compatible core x.2 y.2 := by
  simp only [ChoicePath.compatible, agrees [x.2,y.2] (by simp [List.subset_def,options_scope x hx,options_scope y hy])]

private theorem preferred_agrees :
    ChoiceRelaxation.preferred table rows = ChoiceRelaxation.preferred core rows := by
  let pool := ChoicePair.options rows.zipIdx

  have conflicts (a b : ChoicePair.Choice) (ha : a ∈ pool) (hb : b ∈ pool) :
      ChoiceMatching.conflict table a b = ChoiceMatching.conflict core a b := by
    unfold ChoiceMatching.conflict
    rw [comp_agrees ha hb]
  have tags : ChoiceMatching.tags table pool = ChoiceMatching.tags core pool := by
    apply List.map_congr_left
    intro a ha
    congr 1
    unfold ChoiceMatching.label
    congr 1
    apply List.find?_congr
    intro b hb
    unfold ChoiceMatching.near
    rw [conflicts a b ha hb]
    congr 1
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor <;> rintro ⟨m,hm,hit⟩ <;> refine ⟨m,hm,?_⟩
    · simpa only [conflicts a m ha hm,conflicts m b hm hb] using hit
    · simpa only [conflicts a m ha hm,conflicts m b hm hb] using hit
  have checkPairs (a b : ChoiceMatching.Tag) (ha : a ∈ ChoiceMatching.tags core pool)
      (hb : b ∈ ChoiceMatching.tags core pool) :
      ChoiceMatching.checkPair table a b = ChoiceMatching.checkPair core a b := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    simp only [ChoiceMatching.checkPair,comp_agrees hx hy]
  have exception : ChoiceRelaxation.exceptions table (ChoiceMatching.tags core pool) =
      ChoiceRelaxation.exceptions core (ChoiceMatching.tags core pool) := by
    unfold ChoiceRelaxation.exceptions
    congr 1
    apply List.flatMap_congr
    intro a ha
    congr 1
    apply List.filter_congr
    intro b hb
    simp only [ChoiceRelaxation.mismatch,checkPairs a b ha hb]
  have verified : ChoiceMatching.verified table (ChoiceMatching.tags core pool) =
      ChoiceMatching.verified core (ChoiceMatching.tags core pool) := by
    unfold ChoiceMatching.verified
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      apply List.all_eq_true.mpr
      intro a ha
      apply List.all_eq_true.mpr
      intro b hb
      rw [← checkPairs a b ha hb]
      exact List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
    · intro h
      apply List.all_eq_true.mpr
      intro a ha
      apply List.all_eq_true.mpr
      intro b hb
      rw [checkPairs a b ha hb]
      exact List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  change ChoiceRelaxation.preferred table rows = _
  unfold ChoiceRelaxation.preferred ChoiceRelaxation.attempt ChoiceRelaxation.checked ChoiceMatching.attempt ChoiceMatching.checked
  change _ = _
  simp only [← show pool = ChoicePair.options rows.zipIdx from rfl, tags, exception, verified]

theorem raw_preferred_stuck : ChoiceRelaxation.preferred core rows = none := by decide +native

theorem actual_368_stuck : ChoiceRelaxation.solve 1 formula = none := by
  simp only [ChoiceRelaxation.solve,PinnedMatching.solveWith,saturated_id,
    PinnedMatching.probeWith,ctx_eq,PinnedMatching.runWith,empty_unblocked,
    Bool.false_eq_true,ite_false,empty_trim,preferred_agrees,raw_preferred_stuck,
    table_stuck,Option.map_none]

end CanonicalResidual.Coverage.K33

#print axioms CanonicalResidual.Coverage.K33.actual_368_stuck
#print axioms CanonicalResidual.Coverage.K33.normalized_id
#print axioms CanonicalResidual.Coverage.K33.no_shape





namespace CanonicalResidual.Coverage

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal

/-- The vertices are the row and slot of a live option. Only cross-row conflicts matter. -/
def graphWith (table rows : CNF Nat) : Instance Vertex :=
  (blocks rows, (sites rows).flatMap fun x =>
    ((sites rows).filter fun y => (x.1.1 < y.1.1) &&
      !ChoicePath.compatible table x.2 y.2).map fun y => (x.1,y.1))

def directGraph (f : CNF Nat) : Instance Vertex :=
  let ctx := ChoiceLearning.context f
  graphWith ctx.1 (PinnedChoices.trim ctx.1 [] ctx.2)

/-- Versions are the imported #366 normalization, #368 solver and #369 Shape. -/
def Escape (f : CNF Nat) : Prop :=
  ChoiceLearning.Fixed 1 f ∧ ChoiceRelaxation.solve 1 f = none ∧
    ¬ ∃ labels : ClassRelaxation.Labels, ClassRelaxation.Shape (directGraph f,labels)

namespace K33

private theorem site_scope (x : Site) (hx : x ∈ sites rows) : x.2 ∈ palette := by
  have inFlat := List.mem_map_of_mem (f := Prod.snd) hx
  rw [sites_values] at inFlat
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp inFlat
  exact scope r hr hl

private theorem raw_graph : graphWith core rows = graph := by decide +native

theorem literal_graph : directGraph formula = graph := by
  simp only [directGraph,ctx_eq,empty_trim]
  rw [← raw_graph]
  unfold graphWith
  congr 1
  apply List.flatMap_congr
  intro x hx
  congr 1
  apply List.filter_congr
  intro y hy
  have pins : [x.2,y.2] ⊆ palette := by simp [List.subset_def,site_scope x hx,site_scope y hy]
  simp only [ChoicePath.compatible,agrees _ pins]

theorem escape : Escape formula := by
  refine ⟨normalized_id ▸ ChoiceLearning.prepareThree_fixed 1 formula,actual_368_stuck,?_⟩
  rw [literal_graph]
  exact fun ⟨labels,h⟩ => no_shape labels h

end K33
end CanonicalResidual.Coverage

#print axioms CanonicalResidual.Coverage.K33.escape


