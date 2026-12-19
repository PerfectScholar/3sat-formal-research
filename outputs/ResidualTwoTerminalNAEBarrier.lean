import ResidualTwoTerminalSearch
import ResidualNAEClosureBarrier

/-! A finite obstruction to the bounded two-terminal projection on NAE encodings. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

theorem minimal_noncolorable_subgraph (edges : Hypergraph) (bad : ¬ ∃ a, Coloring edges a) :
    ∃ small : Hypergraph, small ⊆ edges ∧ (¬ ∃ a, Coloring small a) ∧
      ∀ e ∈ small, ∃ a, Coloring (small.erase e) a := by
  classical
  induction edges using Finset.strongInduction with
  | H edges ih =>
    by_cases minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a
    · exact ⟨edges,fun _ h => h,bad,minimal⟩
    · push Not at minimal
      obtain ⟨e,he,worse⟩ := minimal
      have no : ¬ ∃ a, Coloring (edges.erase e) a := fun ⟨a,colors⟩ => worse a colors
      obtain ⟨small,contained,unsat,minimum⟩ := ih (edges.erase e) (Finset.erase_ssubset he) no
      exact ⟨small,contained.trans (Finset.erase_subset e edges),unsat,minimum⟩

theorem no_small_two_terminal_region (edges : Hypergraph) (k : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (k + 2))
    (noLeaf : ∀ e ∈ edges, ∀ v ∈ e, (edges.filter fun q => v ∈ q).card ≠ 1)
    (border : TwoTerminal.Ends) (inside : TwoTerminal.Names) :
    ¬ TwoTerminal.Allowed (encode edges) k border inside := by
  classical
  rintro ⟨_,_,_,live,active,small,localClosed⟩
  let terminal : Finset Nat := {border.1,border.2}
  let space := inside.toFinset ∪ terminal
  let touched := edges.filter fun e => ∃ v ∈ e, v ∈ inside
  have terminalSmall : terminal.card ≤ 2 := by
    dsimp [terminal]
    by_cases eq : border.1 = border.2 <;> simp [eq]
  have spaceSmall : space.card ≤ k+2 :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((List.toFinset_card_le inside).trans small) terminalSmall)
  have extent (e : Finset Nat) (he : e ∈ touched) : e ⊆ space := by
    obtain ⟨origin,v,there,within⟩ := Finset.mem_filter.mp he
    have rowIn : row e true ∈ TwoTerminal.localRows (encode edges) inside :=
      TwoTerminal.mem_local.mpr ⟨mem_encode.mpr ⟨e,origin,true,rfl⟩,
        (v,true),mem_row.mpr ⟨there,rfl⟩,within⟩
    intro w hw
    have fromClause := localClosed _ rowIn (w,true) (mem_row.mpr ⟨hw,rfl⟩)
    simpa only [space,terminal,Finset.mem_union,List.mem_toFinset,Finset.mem_insert,
      Finset.mem_singleton] using fromClause
  have subset : touched ⊆ edges := Finset.filter_subset ..
  have nonempty : touched.Nonempty := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil inside live
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (active hv))
    obtain ⟨e,he,sign,rfl⟩ := mem_encode.mp hr
    exact ⟨e,Finset.mem_filter.mpr ⟨he,v,(mem_row.mp lit).1,hv⟩⟩
  have unionSmall (t : Hypergraph) (sub : t ⊆ touched) : (t.biUnion id).card ≤ k+2 :=
    (Finset.card_le_card (show t.biUnion id ⊆ space from fun _ h => by
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp h
      exact extent e (sub he) hv)).trans spaceSmall
  have count : touched.card ≤ k+2 := by
    by_contra tooBig
    obtain ⟨t,sub,count⟩ := Finset.exists_subset_card_eq (show k+2 ≤ touched.card by omega)
    have tLive : t.Nonempty := Finset.card_pos.mp (by omega)
    have expandT := expand t (sub.trans subset) tLive count.le
    have bound := unionSmall t sub
    omega
  have expandTouched := expand touched subset nonempty count
  obtain ⟨e,he,v,hv,away,unique⟩ := leaf_off_boundary touched terminal
    (fun q hq => size q (subset hq)) nonempty expandTouched terminalSmall
  have within : v ∈ inside := List.mem_toFinset.mp
    ((Finset.mem_union.mp (extent e he hv)).resolve_right away)
  have same : (touched.filter fun q => v ∈ q) = (edges.filter fun q => v ∈ q) := by
    ext q
    simp only [Finset.mem_filter, touched]
    exact ⟨fun ⟨⟨old,_⟩,vIn⟩ => ⟨old,vIn⟩,fun ⟨old,vIn⟩ => ⟨⟨old,v,vIn,within⟩,vIn⟩⟩
  rw [same] at unique
  exact noLeaf e (subset he) v hv unique

theorem two_terminal_fixed_of_no_leaf (edges : Hypergraph) (k : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (k + 2))
    (noLeaf : ∀ e ∈ edges, ∀ v ∈ e, (edges.filter fun q => v ∈ q).card ≠ 1) :
    TwoTerminal.first k (encode edges) = none ∧ TwoTerminal.run k (encode edges) = encode edges := by
  have none : TwoTerminal.first k (encode edges) = none := by
    cases h : TwoTerminal.first k (encode edges) with
    | none => rfl
    | some q =>
      exact (no_small_two_terminal_region edges k size expand noLeaf q.1 q.2
        (TwoTerminal.first_spec h).1).elim
  have stable (n : Nat) : (TwoTerminal.step k)^[n] (encode edges) = encode edges := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Function.iterate_succ_apply,TwoTerminal.step,none] using ih
  exact ⟨none, stable _⟩

theorem joint_obstruction (edges : Hypergraph) (k : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 5 (k+2))) (bad : ¬ ∃ a, Coloring edges a) :
    ∃ small : Hypergraph, small ⊆ edges ∧ ¬ (encode small).Satisfiable ∧
      TwoTerminal.run k (encode small) = encode small ∧ ConsequenceClosure.reject (encode small) = false := by
  obtain ⟨small,sub,unsat,minimal⟩ := minimal_noncolorable_subgraph edges bad
  have uniform : ThreeUniform small := fun e he => size e (sub he)
  have withFive : LargeUnions small 5 := fun t ht live size =>
    expand t (ht.trans sub) live (size.trans (le_max_left ..))
  have withCap : LargeUnions small (k+2) := fun t ht live size =>
    expand t (ht.trans sub) live (size.trans (le_max_right ..))
  have noLeaf e he v hv := no_leaf_of_minimal_noncolorable small uniform unsat minimal (e := e) he (v := v) hv
  exact ⟨small,sub,fun ⟨a,model⟩ => unsat ⟨a,eval_encode.mp model⟩,
    (two_terminal_fixed_of_no_leaf small k uniform withCap noLeaf).2,
    closure_never_rejects small uniform withFive⟩

theorem probe_declines_on_subset {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) {g : CNF Nat} (sub : g ⊆ encode edges)
    {depth : Nat} (bounded : depth ≤ 5) : Probe.scan depth g = false := by
  obtain ⟨domain,hull⟩ := has_hull (seed := ∅) size expand (by simp)
  have empty : domain = ∅ := Finset.card_eq_zero.mp (by have h := hull.small; simpa using h)
  subst domain
  have holds : Coloring (Internal edges ∅) (fun _ => false) := by
    intro e he
    obtain ⟨old,contained⟩ := Finset.mem_filter.mp he
    have impossible := Finset.card_le_card contained
    simp [size e old] at impossible
  have survives := survives_hull size expand depth hull holds (by simpa using bounded)
  apply Bool.eq_false_iff.mpr
  intro rejects
  exact LocalRefutation.trace_excludes_survival ((Probe.scan_trace depth _ rejects).mono sub)
    _ _ survives

theorem affine_scope_declines_on_subset {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) {g : CNF Nat} (sub : g ⊆ encode edges) :
    AffineScopes.reject g = false := by
  have trivial : (AffineScopes.extract g).Holds (fun _ => false) := by
    intro e he
    obtain ⟨arity,valid⟩ := AffineScopes.checked_iff.mp (AffineScopes.mem_extract.mp he).2
    apply ConsequenceClosure.affine_trivial_of_uniform (uniform_encode edges size) e arity
    intro r hr
    have length : r.length ≤ 3 := by
      have eq := congrArg List.length (AffineScopes.scopes_of_clause hr)
      simp only [List.length_map] at eq
      exact eq.le.trans arity
    exact ConsequenceClosure.certifies_explained_of_extendsSmall
      (extendsSmall_of_expansion edges size expand) length
      (ConsequenceClosure.certifies_mono sub (valid r hr))
  have consistent := (Cslib.Complexity.XORSAT.solve_eq_true_iff _).mpr ⟨_,trivial⟩
  simp [AffineScopes.reject,consistent]

theorem earlier_probe_and_scope_decline {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) :
    Probe.tryProbe (encode edges) = TwoLayerRecovery.tryBoth (encode edges) ∧
      AffineScopes.retry (encode edges) = none := by
  have sub := (TwoLayerRecovery.step_sublist (encode edges)).subset
  have scan := probe_declines_on_subset size expand sub (depth := 4) (by decide)
  have raw := affine_scope_declines_on_subset size expand (fun _ h => h)
  have prepared := affine_scope_declines_on_subset size expand sub
  simp [Probe.tryProbe,AffineScopes.retry,scan,raw,prepared]

private theorem affine_scope_rows (g : AffineCertificate.Gate) :
    AffineCertificate.rows g =
      AffineScopes.clauses (AffineCertificate.equation g).vars (AffineCertificate.equation g).rhs := by
  obtain ⟨x,y,z,b⟩ := g
  cases b <;> rfl

private theorem explained_superclause {base : CNF Nat} {r q : Clause Nat}
    (h : ConsequenceClosure.Explained base r) (sub : r ⊆ q) :
    ConsequenceClosure.Explained base q := by
  rcases h with valid | ⟨old,member,inside⟩
  · left
    intro a
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (valid a)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,yes⟩
  · exact .inr ⟨old,member,fun _ hl => sub (inside hl)⟩

private theorem legacy_affine_declines {base g : CNF Nat}
    (shape : ConsequenceClosure.UniformTernary base) (explained : ConsequenceClosure.Subsumes base g) :
    AffineCertificate.reject g = false := by
  have trivial : (AffineCertificate.extract g).Holds (fun _ => false) := by
    intro e he
    obtain ⟨origin,found,rfl⟩ := List.mem_map.mp he
    let gate := AffineCertificate.gateAt origin
    have len : (AffineCertificate.equation gate).vars.length ≤ 3 := by
      generalize gate = candidate
      obtain ⟨x,y,z,b⟩ := candidate
      exact le_rfl
    apply ConsequenceClosure.affine_trivial_of_uniform shape _ len
    intro r hr
    have oldRows : r ∈ AffineCertificate.rows gate := (affine_scope_rows gate).symm ▸ hr
    have test := (Bool.and_eq_true_iff.mp (List.mem_filter.mp found).2).2
    have pass := List.all_eq_true.mp test r oldRows
    obtain ⟨q,hq,more⟩ := List.any_eq_true.mp pass
    exact explained_superclause (explained q hq)
      (fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp more l hl))
  have consistent := (Cslib.Complexity.XORSAT.solve_eq_true_iff _).mpr ⟨_,trivial⟩
  simp [AffineCertificate.reject,consistent]

theorem affine_hints_decline_on_subset {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) {g : CNF Nat} (sub : g ⊆ encode edges) :
    AffineCertificate.rejects g = false := by
  have shape := uniform_encode edges size
  have explainRaw : ConsequenceClosure.Subsumes (encode edges) g :=
    fun _ hr => ConsequenceClosure.explained_in (sub hr)
  have explainHints : ConsequenceClosure.Subsumes (encode edges) (g ++ AffineCertificate.checkedRows g) := by
    intro r hr
    rcases List.mem_append.mp hr with old | hint
    · exact explainRaw r old
    obtain ⟨recovered,certified⟩ := List.mem_filter.mp hint
    have small := SupportBlindRecovery.recover_width (fun c hc => (shape c (sub hc)).1.le) r recovered
    exact ConsequenceClosure.certifies_explained_of_extendsSmall (extendsSmall_of_expansion edges size expand)
      small (ConsequenceClosure.certifies_mono sub certified)
  simp [AffineCertificate.rejects, AffineCertificate.rejectWithHints,
    legacy_affine_declines shape explainRaw, legacy_affine_declines shape explainHints]

theorem earlier_entry_reduces_to_tryBoth {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) :
    AffineScopes.tryScopes (encode edges) = TwoLayerRecovery.tryBoth (encode edges) := by
  obtain ⟨probe,retry⟩ := earlier_probe_and_scope_decline size expand
  have direct := affine_hints_decline_on_subset size expand (fun _ h => h)
  have reduced := affine_hints_decline_on_subset size expand (TwoLayerRecovery.step_sublist (encode edges)).subset
  have ordinary : AffineCertificate.tryAffine (encode edges) = TwoLayerRecovery.tryBoth (encode edges) := by
    simpa [AffineCertificate.tryAffine,direct,reduced] using probe
  simp only [AffineScopes.tryScopes,ordinary]
  cases TwoLayerRecovery.tryBoth (encode edges) <;> simp [retry]

theorem erase_fixed_of_minimal {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (names : List Nat)
    (safe : (UniformAutarky.erase names (encode edges)).Satisfiable ↔ (encode edges).Satisfiable) :
    UniformAutarky.erase names (encode edges) = encode edges := by
  classical
  by_cases hit : ∃ e ∈ edges, ∃ v ∈ e, v ∈ names.toFinset
  · obtain ⟨e,he,v,hv,selected⟩ := hit
    obtain ⟨a,color⟩ := minimal e he
    have model : (UniformAutarky.erase names (encode edges)).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨orig,off⟩ := UniformAutarky.mem_erase.mp hr
      obtain ⟨q,hq,b,rfl⟩ := mem_encode.mp orig
      have different : q ≠ e := by
        rintro rfl
        exact off (v,b) (mem_row.mpr ⟨hv,rfl⟩) selected
      exact (CNF.eval_eq_true_iff ..).mp (eval_encode.mpr color) _
        (mem_encode.mpr ⟨q,Finset.mem_erase.mpr ⟨different,hq⟩,b,rfl⟩)
    obtain ⟨w,full⟩ := safe.mp ⟨a,model⟩
    exact (bad ⟨w,eval_encode.mp full⟩).elim
  · apply List.filter_eq_self.mpr
    intro r hr
    exact (List.mem_filter.mp (show r ∈ UniformAutarky.erase names (encode edges) from
      UniformAutarky.mem_erase.mpr ⟨hr,by
        obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
        rintro ⟨v,sign⟩ present selected
        exact hit ⟨e,he,v,(mem_row.mp present).1,selected⟩⟩)).2

theorem earlier_erasures_fixed_of_minimal {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    TwoLayerRecovery.step (encode edges) = encode edges ∧
      AutarkyProfile.prepare (encode edges) = encode edges := by
  let f := encode edges
  have layers : TwoLayerRecovery.step f = f :=
    erase_fixed_of_minimal bad minimal _ (TwoLayerRecovery.step_sat f)
  have profile : AutarkyProfile.step f = f :=
    erase_fixed_of_minimal bad minimal _ (AutarkyProfile.step_sat f)
  have uniform (b : Bool) : UniformAutarky.step f b = f :=
    erase_fixed_of_minimal bad minimal _ (UniformAutarky.step_sat f b)
  have one : AutarkyProfile.round f = f := by
    rw [AutarkyProfile.round,profile,UniformAutarky.prepare_of_fixed (uniform true) (uniform false)]
  have stays (n : Nat) : AutarkyProfile.round^[n] f = f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,one]
  exact ⟨layers, stays _⟩

private theorem row_names (e : Finset Nat) (b : Bool) : ((row e b).map Prod.fst).toFinset = e := by
  ext v
  simp [row,List.map_map,Function.comp_def]

theorem encode_nodup (edges : Hypergraph) (size : ThreeUniform edges) : (encode edges).Nodup := by
  unfold encode
  apply List.nodup_flatMap.mpr
  refine ⟨?_,(Finset.nodup_toList edges).imp ?_⟩
  · intro e he
    have different : row e true ≠ row e false := by
      intro same
      obtain ⟨v,used⟩ := Finset.card_pos.mp (show 0 < e.card by rw [size e (Finset.mem_toList.mp he)]; decide)
      have present : (v,true) ∈ row e false := same ▸ mem_row.mpr ⟨used,rfl⟩
      exact Bool.noConfusion (mem_row.mp present).2
    simp [different]
  · intro e q different
    apply List.disjoint_left.mpr
    intro r hr hq
    have scope (g : Finset Nat) (seen : r ∈ [row g true,row g false]) :
        (r.map Prod.fst).toFinset = g := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl | rfl <;> exact row_names ..
    exact different ((scope e hr).symm.trans (scope q hq))

theorem common_pivot_declines_of_noncolorable {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a) : CommonPivot.tryCommon (encode edges) = none := by
  have pending : (LocalBinary.start (encode edges)).2 = encode edges := by
    apply List.filter_eq_self.mpr
    intro r hr
    simp [LocalBinary.isBinary,(uniform_encode edges size r hr).1]
  have no : CommonPivot.find (encode edges) = none := by
    cases chosen : CommonPivot.find (encode edges) with
    | none => rfl
    | some l =>
      exfalso
      apply bad
      refine ⟨fun v => decide (v ≠ l.1),fun e he => ?_⟩
      have common := (CommonPivot.common_iff _ _).mp (CommonPivot.find_sound chosen)
      obtain ⟨q,hq,same⟩ := common (row e true) (mem_encode.mpr ⟨e,he,true,rfl⟩)
      have present : l.1 ∈ e := same ▸ (mem_row.mp hq).1
      have larger : ({l.1} : Finset Nat).card < e.card := by simp [size e he]
      obtain ⟨v,hv,away⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
      exact ⟨v,hv,l.1,present,by simpa using away,by simp⟩
  simp [CommonPivot.tryCommon,CommonPivot.tryPivot,pending,no]

theorem earlier_entry_remaining_binary {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    AffineScopes.tryScopes (encode edges) =
      (BinaryLookahead.tryLook (encode edges)).elim (BinaryPairScan.tryGroups (encode edges)) some := by
  obtain ⟨layers,profile⟩ := earlier_erasures_fixed_of_minimal bad minimal
  have shape : BinaryLookahead.widthTest (encode edges) = true := by
    unfold BinaryLookahead.widthTest
    exact List.all_eq_true.mpr fun r hr => decide_eq_true ((uniform_encode edges size r hr).1.le)
  have dedup := (encode_nodup edges size).dedup
  rw [earlier_entry_reduces_to_tryBoth size expand]
  unfold TwoLayerRecovery.tryBoth
  rw [ite_eq_left shape,layers,AutarkyProfile.tryUnique,dedup]
  unfold AutarkyProfile.tryProfiles
  rw [ite_eq_left shape,profile]
  change (CommonPivot.tryCommon (encode edges)).elim _ some = _
  rw [common_pivot_declines_of_noncolorable size bad]
  rfl

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.no_small_two_terminal_region
#print axioms CanonicalResidual.NAE.joint_obstruction
#print axioms CanonicalResidual.NAE.earlier_probe_and_scope_decline
#print axioms CanonicalResidual.NAE.earlier_entry_reduces_to_tryBoth
#print axioms CanonicalResidual.NAE.earlier_erasures_fixed_of_minimal
#print axioms CanonicalResidual.NAE.earlier_entry_remaining_binary
