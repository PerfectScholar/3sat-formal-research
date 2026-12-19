import ResidualNAEBatchBarrier

/-! Joint failure of the polynomial preprocessing stages on high-girth NAE instances. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

theorem valid_row_tautological {r : Clause Nat} (valid : ConsequenceClosure.ValidRow r) :
    CanonicalResidual.Tautological r.toFinset := by
  let a (v : Nat) := decide ((v,false) ∈ r)
  obtain ⟨⟨v,b⟩,present,value⟩ := (Clause.eval_eq_true_iff ..).mp (valid a)
  cases b
  · have actual : a v = true := by simp [a,present]
    change a v = false at value
    rw [actual] at value
    contradiction
  · have opposite : (v,false) ∈ r := of_decide_eq_true value
    exact ⟨(v,true),List.mem_toFinset.mpr present,List.mem_toFinset.mpr opposite⟩

private theorem canonical_append_of_explained {f learned : CNF Nat}
    (old : ∀ r ∈ f, r.length = 3 ∧ r.Nodup)
    (new : ∀ r ∈ learned, r.length ≤ 3 ∧ ConsequenceClosure.Explained f r) :
    CanonicalResidual.encode (f ++ learned) = CanonicalResidual.encode f := by
  apply Finset.Subset.antisymm
  · intro s hs
    obtain ⟨packed,noTaut⟩ := Finset.mem_filter.mp hs
    obtain ⟨r,rIn,rfl⟩ := Finset.mem_image.mp packed
    apply Finset.mem_filter.mpr
    refine ⟨?_,noTaut⟩
    rcases List.mem_append.mp (List.mem_toFinset.mp rIn) with present | extra
    · exact Finset.mem_image.mpr ⟨r,List.mem_toFinset.mpr present,rfl⟩
    · obtain ⟨short,explain⟩ := new r extra
      rcases explain with valid | ⟨q,hq,sub⟩
      · exact (noTaut (valid_row_tautological valid)).elim
      · have inclusion : q.toFinset ⊆ r.toFinset := fun _ hl => List.mem_toFinset.mpr
          (sub (List.mem_toFinset.mp hl))
        have count : q.toFinset.card = 3 :=
          (List.toFinset_card_of_nodup (old q hq).2).trans (old q hq).1
        have same := Finset.eq_of_subset_of_card_le inclusion (by rw [count]; exact (List.toFinset_card_le _).trans short)
        exact Finset.mem_image.mpr ⟨q,List.mem_toFinset.mpr hq,same⟩
  · intro s hs
    obtain ⟨packed,noTaut⟩ := Finset.mem_filter.mp hs
    obtain ⟨r,rIn,rfl⟩ := Finset.mem_image.mp packed
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨r,List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp rIn)),rfl⟩,noTaut⟩

theorem canonical_closure_fixed {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) :
    CanonicalResidual.encode (ConsequenceClosure.closedFormula (encode edges)) =
      CanonicalResidual.encode (encode edges) := by
  let f := encode edges
  let p := ConsequenceClosure.prepare f
  change CanonicalResidual.encode (f ++ ConsequenceClosure.atRound p p.2.1.length) = _
  apply canonical_append_of_explained
  · intro r hr
    have shape := uniform_encode edges size r hr
    exact ⟨shape.1,List.Nodup.of_map Prod.fst shape.2.1⟩
  · intro r hr
    have width := (ConsequenceClosure.mem_shortWords.mp
      ((ConsequenceClosure.atRound_sublist p _).subset hr)).1
    exact ⟨width,ConsequenceClosure.uniform_closure_explained (uniform_encode edges size)
      (extendsSmall_of_expansion edges size expand) _ r hr⟩

private theorem finishBinary_declines {f : CNF Nat} {r : Clause Nat} (present : r ∈ f)
    (wide : 2 < r.length) : TwoTerminal.finishBinary f = none := by
  have guard : (f.all fun r => decide (r.length ≤ 2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    exact (Nat.not_le_of_lt wide) (of_decide_eq_true (List.all_eq_true.mp accepted r present))
  change (if f.all (fun r => decide (r.length ≤ 2)) then some (Cslib.Complexity.TwoSAT.solve f) else none) = none
  simp [guard]

theorem entry_reaches_exact_fallback (k outer cap : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 5 (k+2))) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    TwoTerminal.decideWithProjection k outer cap (encode edges) =
      TwoLayerRecovery.decideWithBoth outer cap (ConsequenceClosure.closedFormula (encode edges)) := by
  let f := encode edges
  have five : LargeUnions edges 5 := fun t sub live n => expand t sub live (n.trans (le_max_left ..))
  have small : LargeUnions edges (k+2) := fun t sub live n => expand t sub live (n.trans (le_max_right ..))
  have noLeaf e he v hv := no_leaf_of_minimal_noncolorable edges size bad minimal (e := e) he (v := v) hv
  have fixed : TwoTerminal.run k f = f := (two_terminal_fixed_of_no_leaf edges k size small noLeaf).2
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < edges.card from
    (by decide : 0 < 5).trans (many_edges_of_noncolorable size five bad))
  have present : row e true ∈ f := mem_encode.mpr ⟨e,he,true,rfl⟩
  have noBinary := finishBinary_declines present (by rw [(shape_encode size _ present).1]; decide)
  have width : (f.all fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (shape_encode size r hr).1.le)
  change TwoTerminal.decideWithProjection k outer cap f =
    TwoLayerRecovery.decideWithBoth outer cap (ConsequenceClosure.closedFormula f)
  change (if f.all (fun r => decide (r.length ≤ 3)) then
      match TwoTerminal.finishBinary (TwoTerminal.run k f) with
      | some b => b
      | none => ConsequenceClosure.decideWithClosure outer cap (TwoTerminal.run k f)
    else false) = _
  rw [ite_eq_left width,fixed,noBinary]
  have noScope : AffineScopes.tryScopes f = none := scopes_decline_of_minimal size five bad minimal
  unfold ConsequenceClosure.decideWithClosure
  rw [noScope]
  change (if ConsequenceClosure.reject f then false
    else TwoLayerRecovery.decideWithBoth outer cap (ConsequenceClosure.closedFormula f)) = _
  rw [closure_never_rejects edges size five]
  rfl

theorem minimal_fallback_witness (k : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 5 (k+2))) (bad : ¬ ∃ a, Coloring edges a) :
    ∃ small : Hypergraph, small ⊆ edges ∧ ¬ (encode small).Satisfiable ∧
      CanonicalResidual.encode (ConsequenceClosure.closedFormula (encode small)) =
        CanonicalResidual.encode (encode small) ∧
      ∀ outer cap, TwoTerminal.decideWithProjection k outer cap (encode small) =
        TwoLayerRecovery.decideWithBoth outer cap (ConsequenceClosure.closedFormula (encode small)) := by
  obtain ⟨small,sub,unsat,minimal⟩ := minimal_noncolorable_subgraph edges bad
  have uniform : ThreeUniform small := fun e he => size e (sub he)
  have large : LargeUnions small (max 5 (k+2)) := fun t ht live count => expand t (ht.trans sub) live count
  have five : LargeUnions small 5 := fun t ht live count => large t ht live (count.trans (le_max_left ..))
  exact ⟨small,sub,fun ⟨a,model⟩ => unsat ⟨a,eval_encode.mp model⟩,
    canonical_closure_fixed uniform five,fun outer cap =>
      entry_reaches_exact_fallback k outer cap uniform large unsat minimal⟩

theorem erase_retains_original {edges : Hypergraph} {f : CNF Nat} {names : List Nat}
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    (explained : ConsequenceClosure.Subsumes (encode edges) f) (before : encode edges ⊆ f)
    (bad : ¬ (UniformAutarky.erase names f).Satisfiable) :
    encode edges ⊆ UniformAutarky.erase names f := by
  intro r hr
  refine UniformAutarky.mem_erase.mpr ⟨before hr,?_⟩
  intro l used selected
  obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
  obtain ⟨v,sign⟩ := l
  have chosen : v ∈ e := (mem_row.mp used).1
  obtain ⟨a,colors⟩ := minimal e he
  apply bad
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro q hq
  obtain ⟨origin,untouched⟩ := UniformAutarky.mem_erase.mp hq
  apply ConsequenceClosure.explained_eval (explained q origin)
  intro prior hprior sub
  obtain ⟨g,hg,c,rfl⟩ := mem_encode.mp hprior
  have different : g ≠ e := fun eq => by
    subst g
    exact untouched (v,c) (sub (mem_row.mpr ⟨chosen,rfl⟩)) selected
  exact (CNF.eval_eq_true_iff ..).mp (eval_encode.mpr colors) _
    (mem_encode.mpr ⟨g,Finset.mem_erase.mpr ⟨different,hg⟩,c,rfl⟩)

private theorem canonical_mono {f g : CNF Nat} (sub : f ⊆ g) :
    CanonicalResidual.encode f ⊆ CanonicalResidual.encode g := by
  intro c hc
  obtain ⟨packed,noTaut⟩ := Finset.mem_filter.mp hc
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp packed
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,List.mem_toFinset.mpr
    (sub (List.mem_toFinset.mp hr)),rfl⟩,noTaut⟩

theorem fallback_preparation_between {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    let raw := encode edges
    let closed := ConsequenceClosure.closedFormula raw
    let prepared := AutarkyProfile.prepare (TwoLayerRecovery.step closed).dedup
    raw ⊆ prepared ∧ prepared ⊆ closed := by
  let raw := encode edges
  let closed := ConsequenceClosure.closedFormula raw
  let stays (g : CNF Nat) : Prop := raw ⊆ g ∧ g ⊆ closed ∧ ¬ g.Satisfiable
  have learned : ConsequenceClosure.Subsumes raw closed := by
    intro r hr
    rcases List.mem_append.mp hr with original | learned
    · exact ConsequenceClosure.explained_in original
    · exact ConsequenceClosure.uniform_closure_explained
        (uniform_encode edges size) (extendsSmall_of_expansion edges size expand) _ r learned
  have erase {g : CNF Nat} {names : List Nat} (preserves : (UniformAutarky.erase names g).Satisfiable ↔
        g.Satisfiable) (input : stays g) : stays (UniformAutarky.erase names g) := by
    have no := fun model => input.2.2 (preserves.mp model)
    refine ⟨erase_retains_original minimal (fun r hr => learned r (input.2.1 hr)) input.1 no,?_,no⟩
    exact fun _ hr => input.2.1 (UniformAutarky.mem_erase.mp hr).1
  have initial : stays closed := ⟨fun _ h => List.mem_append_left _ h,fun _ h => h,
    fun ⟨a,holds⟩ => bad ⟨a,eval_encode.mp ((ConsequenceClosure.closedFormula_eval raw a).symm.trans holds)⟩⟩
  have layer : stays (TwoLayerRecovery.step closed) := erase (TwoLayerRecovery.step_sat closed) initial
  have distinct : stays (TwoLayerRecovery.step closed).dedup := by
    refine ⟨fun _ h => List.mem_dedup.mpr (layer.1 h),fun _ h => layer.2.1 (List.mem_dedup.mp h),?_⟩
    rintro ⟨a,holds⟩
    apply layer.2.2
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp holds r (List.mem_dedup.mpr hr)⟩
  have uniform {g : CNF Nat} (h : stays g) (b : Bool) : stays (UniformAutarky.step g b) :=
    erase (UniformAutarky.step_sat g b) h
  have baseRound {g : CNF Nat} (h : stays g) : stays (UniformAutarky.round g) :=
    uniform (uniform h true) false
  have repeat_stays {reducer : CNF Nat → CNF Nat} (step : ∀ g, stays g → stays (reducer g))
      (times : Nat) (g : CNF Nat) (h : stays g) : stays (reducer^[times] g) := by
    induction times with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  have profileRound {g : CNF Nat} (h : stays g) : stays (AutarkyProfile.round g) := by
    have after : stays (AutarkyProfile.step g) := erase (AutarkyProfile.step_sat g) h
    exact repeat_stays (fun _ input => baseRound input) _ _ after
  let trimmed := (TwoLayerRecovery.step closed).dedup
  have output : stays (AutarkyProfile.prepare trimmed) :=
    repeat_stays (fun _ input => profileRound input) (trimmed.length+1) trimmed distinct
  exact ⟨output.1,output.2.1⟩

theorem fallback_preparation_preserves_key {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    CanonicalResidual.encode (AutarkyProfile.prepare
      (TwoLayerRecovery.step (ConsequenceClosure.closedFormula (encode edges))).dedup) =
      CanonicalResidual.encode (encode edges) := by
  have output := fallback_preparation_between size expand bad minimal
  have left := canonical_mono output.1
  have right := canonical_mono output.2
  exact Finset.Subset.antisymm (fun _ hc => by
    have seen := right hc
    change _ ∈ CanonicalResidual.encode (ConsequenceClosure.closedFormula (encode edges)) at seen
    rw [canonical_closure_fixed size expand] at seen
    exact seen) left

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.canonical_closure_fixed
#print axioms CanonicalResidual.NAE.entry_reaches_exact_fallback
#print axioms CanonicalResidual.NAE.minimal_fallback_witness
#print axioms CanonicalResidual.NAE.fallback_preparation_preserves_key
