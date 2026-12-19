import SharedCofactorSearchFixture

namespace CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture

open Cslib.Logic.PL ProjectionWidth SemanticSupport
open BinaryAffine (Lit blocked boundary binaryCore)
open ConsequenceClosure (shortWords mem_shortWords)

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

def palette : List Lit := (List.range 13).flatMap fun v => [(v,false),(v,true)]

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

private theorem tag_eval (v : Nat) (a : Nat → Bool) :
    Clause.eval a [(v,true),(v,false)] = true := by
  cases h : a v <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h]

private theorem signed_blocked_exact (pins : List Lit) (covered : pins ⊆ palette) :
    blocked signedTable pins = true ↔ ¬ ∃ a, core.eval a = true ∧ BoundaryStates.Fits a pins := by
  constructor
  · intro blockedPins
    rintro ⟨a,model,fit⟩
    obtain ⟨r,hr,violated⟩ := List.any_eq_true.mp blockedPins
    have good : r.eval a = true := by
      rcases List.mem_append.mp hr with old | tag
      · exact (CNF.eval_eq_true_iff ..).mp model r old
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp tag
        exact tag_eval v a
    have bad : r.eval a = false := (BinaryAffine.pins_miss r a).mp (by
      intro lit hl
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      exact fit _ (List.contains_iff_mem.mp (List.all_eq_true.mp violated u hu)))
    exact Bool.false_ne_true (bad.symm.trans good)
  · intro no
    apply Bool.eq_true_of_not_eq_false
    intro live
    let a (v : Nat) := pins.contains (v,true)
    have denies (r : Clause Nat) (seen : r ∈ signedTable)
        (all : ∀ l ∈ r, Unate.flip l ∈ pins) : False := by
      have bad : blocked signedTable pins = true := List.any_eq_true.mpr
        ⟨r,seen,List.all_eq_true.mpr (fun l hl => List.contains_iff_mem.mpr (all l hl))⟩
      exact Bool.false_ne_true (live.symm.trans bad)
    have audit : core.all negPair = true := by decide +kernel
    have model : core.eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun r hr => by
      obtain ⟨u,v,rfl⟩ := negPair_spec (List.all_eq_true.mp audit r hr)
      cases hu : a u <;> cases hv : a v <;> simp [Clause.eval_cons,Literal.eval,hu,hv]
      have uHeld : (u,true) ∈ pins := List.contains_iff_mem.mp hu
      have vHeld : (v,true) ∈ pins := List.contains_iff_mem.mp hv
      exact (denies _ (List.mem_append_left _ hr) (by simp [Unate.flip,uHeld,vHeld])).elim)
    have tags : palette.all (fun l => signedTable.contains [(l.1,true),(l.1,false)]) = true := by
      decide +kernel
    apply no
    refine ⟨a,model,?_⟩
    rintro ⟨v,s⟩ used
    cases s
    · change a v = false
      apply Bool.eq_false_iff.mpr
      intro yes
      have first : (v,true) ∈ pins := List.contains_iff_mem.mp yes
      have tag : ([(v,true),(v,false)] : Clause Nat) ∈ signedTable := List.contains_iff_mem.mp
        (List.all_eq_true.mp tags (v,false) (covered used))
      exact denies _ tag (by simp [Unate.flip,first,used])
    · exact List.contains_iff_mem.mpr used

private theorem agrees (pins : List Lit) (covered : pins ⊆ palette) :
    blocked table pins = blocked signedTable pins := by
  have audit : palette.all (fun l => (boundary formula).contains (Unate.flip l)) = true := by decide +kernel
  have visible : ∀ l ∈ pins, Unate.flip l ∈ boundary formula := fun l h =>
    List.contains_iff_mem.mp (List.all_eq_true.mp audit l (covered h))
  rw [table_eq,setup_view]
  apply Bool.eq_iff_iff.mpr
  have first := BinaryAffine.summary_blocks_iff (BinaryAffine.binaryCore_width formula) visible
  rw [core_eq] at first
  exact first.trans (signed_blocked_exact pins covered).symm

private def sample (mask : Nat) (v : Nat) : Bool := mask.testBit v

private def shortCases (ms : List Nat) (r : Clause Nat) : Bool :=
  (r.any fun l => r.contains (Unate.flip l)) || blocked core (r.map Unate.flip) ||
  ms.any (fun m => formula.eval (sample m) && !(r.eval (sample m)))

private theorem short_audit :
    let ms := [585,5302,2338,7772,5001,727,2125,1314,2337,593,841,2345]
    (shortWords (boundary formula) 2).all (shortCases ms) = true := by
  decide +native

theorem short_extension {r : Clause Nat} (small : r.length ≤ 2) (near : r ⊆ boundary formula)
    (novel : ∃ a, (binaryCore formula).eval a = true ∧ r.eval a = false) :
    ∃ a, formula.eval a = true ∧ r.eval a = false := by
  have h := List.all_eq_true.mp short_audit r (mem_shortWords.mpr ⟨small,near⟩)
  simp only [shortCases, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨a,model,no⟩ := novel
  have fail := (BinaryAffine.pins_miss r a).mpr no
  rcases h with (clash | hit) | ⟨m,_,hm,hn⟩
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
  · exact ⟨sample m,hm,hn⟩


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
  have audit : palette.all (fun x => !blocked signedTable [x]) = true := by decide +kernel
  exact List.all_eq_true.mp audit l (scope r hr hl)


private theorem options_scope (x : ChoicePair.Choice) (hx : x ∈ ChoicePair.options rows.zipIdx) :
    x.2 ∈ palette := by
  obtain ⟨d,hd,fromRow⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp fromRow
  have seen := List.mem_map_of_mem (f := Prod.fst) hd
  rw [List.zipIdx_map_fst] at seen
  exact scope d.1 seen hl

private theorem comp_agrees {x y : ChoicePair.Choice}
    (hx : x ∈ ChoicePair.options rows.zipIdx) (hy : y ∈ ChoicePair.options rows.zipIdx) :
    ChoicePath.compatible table x.2 y.2 = ChoicePath.compatible signedTable x.2 y.2 := by
  simp only [ChoicePath.compatible, agrees [x.2,y.2] (by simp [List.subset_def,options_scope x hx,options_scope y hy])]

private theorem preferred_agrees :
       ChoiceRelaxation.preferred table rows = ChoiceRelaxation.preferred signedTable rows ∧
    ChoiceRelaxation.exceptions table (ChoiceMatching.tags table (ChoicePair.options rows.zipIdx)) =
     ChoiceRelaxation.exceptions signedTable (ChoiceMatching.tags signedTable (ChoicePair.options rows.zipIdx)) := by
  let pool := ChoicePair.options rows.zipIdx

  have conflicts (a b : ChoicePair.Choice) (ha : a ∈ pool) (hb : b ∈ pool) :
      ChoiceMatching.conflict table a b = ChoiceMatching.conflict signedTable a b := by
    unfold ChoiceMatching.conflict
    rw [comp_agrees ha hb]
  have tags : ChoiceMatching.tags table pool = ChoiceMatching.tags signedTable pool := by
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
  have checkPairs (a b : ChoiceMatching.Tag) (ha : a ∈ ChoiceMatching.tags signedTable pool)
      (hb : b ∈ ChoiceMatching.tags signedTable pool) :
      ChoiceMatching.checkPair table a b = ChoiceMatching.checkPair signedTable a b := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    simp only [ChoiceMatching.checkPair,comp_agrees hx hy]
  have exception : ChoiceRelaxation.exceptions table (ChoiceMatching.tags signedTable pool) =
      ChoiceRelaxation.exceptions signedTable (ChoiceMatching.tags signedTable pool) := by
    unfold ChoiceRelaxation.exceptions
    congr 1
    apply List.flatMap_congr
    intro a ha
    congr 1
    apply List.filter_congr
    intro b hb
    simp only [ChoiceRelaxation.mismatch,checkPairs a b ha hb]
  have verified : ChoiceMatching.verified table (ChoiceMatching.tags signedTable pool) =
      ChoiceMatching.verified signedTable (ChoiceMatching.tags signedTable pool) := by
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
  refine ⟨?_, by rw [← show pool = ChoicePair.options rows.zipIdx from rfl, tags, exception]⟩
  unfold ChoiceRelaxation.preferred ChoiceRelaxation.attempt ChoiceRelaxation.checked ChoiceMatching.attempt ChoiceMatching.checked
  simp only [← show pool = ChoicePair.options rows.zipIdx from rfl, tags, exception, verified]

theorem fixed_366 : ChoiceLearning.Fixed 1 formula :=
  normalized_id ▸ ChoiceLearning.prepareThree_fixed 1 formula

private theorem summary_fallback : ChoiceHelly.run table rows = none :=
  (ChoiceHelly.run_congr scope (fun pins _ => agrees pins)).trans raw_fallback_declines

theorem actual_368 : ChoiceRelaxation.solve 1 formula = none := by
  simp only [ChoiceRelaxation.solve,PinnedMatching.solveWith,saturated_id,
    PinnedMatching.probeWith,ctx_eq,PinnedMatching.runWith,empty_unblocked,
    Bool.false_eq_true,ite_false,empty_trim,preferred_agrees.1,raw_matcher_declines,
    summary_fallback,Option.map_none]

/-- Reuse exactly the live options read by #368. The signed finite table is
only a replay shortcut for #374's original graph, not a new representation. -/
theorem actual_direct_graph : directGraph formula = graphWith signedTable rows := by
  have sites_in (s : ConflictTransversal.Site) (hs : s ∈ ConflictTransversal.sites rows) :
      s.2 ∈ palette := by
    have found := List.mem_map_of_mem (f := Prod.snd) hs
    rw [ConflictTransversal.sites_values] at found
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp found
    exact scope r hr hl
  simp only [directGraph,ctx_eq,empty_trim]
  unfold graphWith
  congr 1
  apply List.flatMap_congr
  intro x hx
  congr 1
  apply List.filter_congr
  intro y hy
  have pins : [x.2,y.2] ⊆ palette := by simp [List.subset_def,sites_in x hx,sites_in y hy]
  simp only [ChoicePath.compatible,agrees _ pins]

end CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture.fixed_366
#print axioms CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture.actual_368
