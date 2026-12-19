import ResidualScopeAffineFeedbackFixed
import ResidualNAESparseExistence

/-! Four-edge expansion leaves both feedback tests unchanged on a NAE encoding. -/
namespace CanonicalResidual.ScopeAffineFeedback

open Cslib.Logic.PL
open NAE (Hypergraph ThreeUniform LargeUnions Coloring Agrees Mixed)
open SameScopeTrim (Table scope group table value)
open ScopeConsistency (Reads Tables emptyTable)
open ScopeAffineSamples (AffineReads xorTriple board board_exact)

private abbrev domain (es : Hypergraph) : Finset Nat := es.biUnion id

private theorem edge_in_domain {es : Hypergraph} {e : Finset Nat} (he : e ∈ es) : e ⊆ domain es :=
  fun _ used => Finset.mem_biUnion.mpr ⟨e,he,used⟩

private theorem domain_union (es fs : Hypergraph) : domain (es ∪ fs) = domain es ∪ domain fs := by
  ext v
  simp [Finset.mem_biUnion,or_and_right,exists_or]

private theorem outside_count {edges base future : Hypergraph} (uniform : ThreeUniform edges)
    (expansion : LargeUnions edges 4) (baseSub : base ⊆ edges) (futureSub : future ⊆ edges)
    (baseSmall : base.card ≤ 2) (futureSmall : future.card ≤ 2) (futureLive : future.Nonempty)
    (separate : Disjoint base future) : 2*future.card ≤ (domain future \ domain base).card + 1 := by
  have total : (base ∪ future).card = base.card + future.card := Finset.card_union_of_disjoint separate
  have lower := expansion (base ∪ future) (Finset.union_subset baseSub futureSub)
    (futureLive.mono Finset.subset_union_right) (by omega)
  have unionSize : (domain (base ∪ future)).card = (domain base).card + (domain future \ domain base).card := by
    have disjoint : Disjoint (domain base) (domain future \ domain base) := Finset.sdiff_disjoint.symm
    rw [domain_union,← Finset.union_sdiff_self_eq_union,Finset.card_union_of_disjoint disjoint]
  have anchored : (domain base).card ≤ base.card * 3 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun e he => (uniform e (baseSub he)).le)
  change 2*(base ∪ future).card + 1 ≤ (domain (base ∪ future)).card at lower
  rw [total,unionSize] at lower
  omega

private theorem outside_leaf {edges base future : Hypergraph} (uniform : ThreeUniform edges)
    (expansion : LargeUnions edges 4) (baseSub : base ⊆ edges) (futureSub : future ⊆ edges)
    (baseSmall : base.card ≤ 2) (futureSmall : future.card ≤ 2) (live : future.Nonempty)
    (separate : Disjoint base future) :
    ∃ e ∈ future, ∃ v ∈ e, v ∉ domain base ∧ ∀ q ∈ future, v ∈ q → q = e := by
  classical
  have enough := outside_count uniform expansion baseSub futureSub baseSmall futureSmall live separate
  by_cases one : future.card = 1
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (domain future \ domain base).card by omega)
    obtain ⟨outside,off⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e,he,here⟩ := Finset.mem_biUnion.mp outside
    exact ⟨e,he,v,here,off,fun _ hq _ => Finset.card_le_one_iff.mp one.le hq he⟩
  · have two : future.card = 2 := by have := Finset.card_pos.mpr live; omega
    obtain ⟨e,f,ne,shape⟩ := Finset.card_eq_two.mp two
    have both := NAE.pair_overlap_of_expand uniform expansion (by decide : 2 ≤ 4)
      (futureSub (show e ∈ future by simp [shape])) (futureSub (show f ∈ future by simp [shape])) ne
    obtain ⟨v,hv,separateV⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (e ∩ f).card < (domain future \ domain base).card by omega)
    obtain ⟨outside,off⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨q,hq,here⟩ := Finset.mem_biUnion.mp outside
    refine ⟨q,hq,v,here,off,fun r hr there => ?_⟩
    have eqQ : q = e ∨ q = f := by simpa only [shape,Finset.mem_insert,Finset.mem_singleton] using hq
    have eqR : r = e ∨ r = f := by simpa only [shape,Finset.mem_insert,Finset.mem_singleton] using hr
    rcases eqQ with rfl | rfl <;> rcases eqR with rfl | rfl
    · rfl
    · exact (separateV (Finset.mem_inter.mpr ⟨here,there⟩)).elim
    · exact (separateV (Finset.mem_inter.mpr ⟨there,here⟩)).elim
    · rfl

private theorem extend_future {edges base future : Hypergraph} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges 4) (baseSub : base ⊆ edges) (baseSmall : base.card ≤ 2)
    (futureSub : future ⊆ edges) (futureSmall : future.card ≤ 2) (separate : Disjoint base future)
    (a : Nat → Bool) : ∃ b, Agrees (domain base) a b ∧ Coloring future b := by
  classical
  induction future using Finset.strongInductionOn
  · rename_i future ih
    by_cases live : future.Nonempty
    · obtain ⟨e,he,v,hv,off,unique⟩ :=
        outside_leaf uniform expands baseSub futureSub baseSmall futureSmall live separate
      have cut := Finset.erase_subset e future
      obtain ⟨b,kept,model⟩ := ih (future.erase e) (Finset.erase_ssubset he) (cut.trans futureSub)
        ((Finset.card_le_card cut).trans futureSmall) (separate.mono_right cut)
      have other : ({v} : Finset Nat).card < e.card := by rw [uniform e (futureSub he),Finset.card_singleton]; decide
      obtain ⟨w,hw,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card other
      let c := Function.update b v (!(b w))
      have atOld : c w = b w := Function.update_of_ne (show w ≠ v by simpa using ne) _ _
      have atNew : c v = !(b w) := by simp [c]
      have own : Mixed e c := by
        cases h : b w
        · exact ⟨v,hv,w,hw,by simp [atNew,h],atOld.trans h⟩
        · exact ⟨w,hw,v,hv,atOld.trans h,by simp [atNew,h]⟩
      refine ⟨c,fun u hu => ?_,fun q hq => ?_⟩
      · have untouched : u ≠ v := fun eq => off (eq ▸ hu)
        exact (Function.update_of_ne untouched _ _).trans (kept u hu)
      · by_cases equal : q = e
        · exact equal.symm ▸ own
        · apply NAE.mixed_transfer (model q (Finset.mem_erase.mpr ⟨equal,hq⟩))
          intro y hy
          have untouched : y ≠ v := by
            intro same
            subst y
            exact equal (unique q hq hy)
          exact Function.update_of_ne untouched _ _
    · have empty := Finset.not_nonempty_iff_eq_empty.mp live
      exact ⟨a,fun _ _ => rfl,by simp [Coloring,empty]⟩

theorem extend_two_blocks {edges base requested : Hypergraph} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges 4) (baseSub : base ⊆ edges) (requestedSub : requested ⊆ edges)
    (baseSmall : base.card ≤ 2) (requestedSmall : requested.card ≤ 2) {a : Nat → Bool}
    (baseModel : Coloring base a) : ∃ b, Agrees (domain base) a b ∧ Coloring requested b := by
  classical
  let future := requested \ base
  have sub : future ⊆ requested := Finset.sdiff_subset
  obtain ⟨b,kept,model⟩ := extend_future uniform expands baseSub baseSmall (sub.trans requestedSub)
    ((Finset.card_le_card sub).trans requestedSmall) Finset.sdiff_disjoint.symm a
  refine ⟨b,kept,fun e used => ?_⟩
  by_cases old : e ∈ base
  · exact NAE.mixed_transfer (baseModel e old) (fun v hv => kept v (edge_in_domain old hv))
  · exact model e (Finset.mem_sdiff.mpr ⟨used,old⟩)

private theorem row_scope (e : Finset Nat) (b : Bool) (v : Nat) : v ∈ scope (NAE.row e b) ↔ v ∈ e := by
  simp [scope,NAE.row,List.map_map,Function.comp_def]

private theorem group_mixed {edges : Hypergraph} {e : Finset Nat} (he : e ∈ edges) (b : Bool) (a : Nat → Bool) :
    (group (NAE.encode edges) (NAE.row e b)).eval a = true ↔ Mixed e a := by
  constructor
  · intro model
    have both (s : Bool) : (NAE.row e s).eval a = true := by
      have occurs : NAE.row e s ∈ group (NAE.encode edges) (NAE.row e b) :=
        List.mem_filter.mpr ⟨NAE.mem_encode.mpr ⟨e,he,s,rfl⟩,
          SameScopeTrim.equalScope_exact.mpr (fun v => (row_scope e b v).trans (row_scope e s v).symm)⟩
      exact (CNF.eval_eq_true_iff ..).mp model _ occurs
    obtain ⟨v,hv,yes⟩ := NAE.eval_row.mp (both true)
    obtain ⟨w,hw,no⟩ := NAE.eval_row.mp (both false)
    exact ⟨v,hv,w,hw,yes,no⟩
  · intro mixed
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨f,hf,s,rfl⟩ := NAE.mem_encode.mp (List.mem_filter.mp used).1
    have shared := SameScopeTrim.equalScope_exact.mp (List.mem_filter.mp used).2
    have same : f = e := by
      ext v
      exact (row_scope f s v).symm.trans ((shared v).symm.trans (row_scope e b v))
    subst f
    obtain ⟨v,hv,w,hw,yes,no⟩ := mixed
    cases s
    · exact NAE.eval_row.mpr ⟨w,hw,no⟩
    · exact NAE.eval_row.mpr ⟨v,hv,yes⟩

private theorem original_description {edges : Hypergraph} (uniform : ThreeUniform edges) {t : Table}
    (seen : t ∈ ScopeConsistency.tables (NAE.encode edges)) :
    ∃ es ⊆ edges, es.card ≤ 1 ∧ t.1.toFinset = domain es ∧ ∀ a, Reads t a ↔ Coloring es a := by
  obtain ⟨entry,present,rfl⟩ := List.mem_map.mp seen
  obtain ⟨r,hr,rfl⟩ := SameScopeTrim.entry_source present
  obtain ⟨e,he,b,shape⟩ := NAE.mem_encode.mp (SameScopeTrim.headOfScope_mem hr).1
  generalize SameScopeTrim.headOfScope (NAE.encode edges) r = head at shape ⊢
  subst head
  refine ⟨{e},Finset.singleton_subset_iff.mpr he,(by simp),?_,?_⟩
  · ext v
    simp [table,row_scope]
  · intro a
    have three : (NAE.row e b).length ≤ 3 := by simp [NAE.row,uniform e he]
    rw [ScopeConsistency.reads_table _ three,group_mixed he]
    simp [Coloring]

theorem lifted_description {edges : Hypergraph} (uniform : ThreeUniform edges) {t : Table}
    (seen : t ∈ ScopePairLift.lift (ScopeConsistency.tables (NAE.encode edges))) :
    ∃ es ⊆ edges, es.card ≤ 2 ∧ t.1.toFinset = domain es ∧ ∀ a, Reads t a ↔ Coloring es a := by
  rcases ScopePairLift.lift_source seen with direct | ⟨l,hl,r,hr,rfl⟩
  · obtain ⟨es,sub,small,shape,sound⟩ := original_description uniform direct
    exact ⟨es,sub,small.trans (by decide),shape,sound⟩
  · obtain ⟨L,hL,sL,nL,fL⟩ := original_description uniform hl
    obtain ⟨R,hR,sR,nR,fR⟩ := original_description uniform hr
    refine ⟨L∪R,Finset.union_subset hL hR,(Finset.card_union_le ..).trans (by omega),?_,?_⟩
    · ext v
      simp only [domain_union,Finset.mem_union,← nL,← nR,List.mem_toFinset]
      exact ScopePairLift.names_exact l r v
    · intro a
      rw [ScopePairLift.reads_fuse,fL,fR]
      constructor
      · rintro ⟨left,right⟩ e used
        exact (Finset.mem_union.mp used).elim (left e) (right e)
      · exact fun all => ⟨fun e used => all e (Finset.mem_union_left _ used),
          fun e used => all e (Finset.mem_union_right _ used)⟩

theorem expanded_nae_fixed {edges : Hypergraph} (uniform : ThreeUniform edges) (expands : LargeUnions edges 4) :
    let ts := ScopePairLift.lift (ScopeConsistency.tables (NAE.encode edges))
    advance ts = ts ∧ emptyTable ts = false := by
  let ts := ScopePairLift.lift (ScopeConsistency.tables (NAE.encode edges))
  have free (t : Table) (ht : t ∈ ts) (a : Nat → Bool) : AffineReads t a := by
    obtain ⟨es,sub,small,_,correct⟩ := lifted_description uniform ht
    have shape : ThreeUniform es := fun e he => uniform e (sub he)
    have localExpand : LargeUnions es es.card := fun block inBlock nonempty few =>
      expands block (inBlock.trans sub) nonempty (few.trans (small.trans (by decide)))
    apply NAE.spans_anchored_slice shape localExpand ∅ a (by simp) (P := AffineReads t)
    · simp [NAE.anchoredEdges]
    · intro x y z hx hy hz
      have result := ScopeAffineSamples.affineReads_triple t x y z hx hy hz
      convert result using 1
      funext v
      simp [xorTriple,Bool.add_eq_xor]
    · exact fun b _ model => ScopeAffineSamples.reads_affine ((correct b).mpr model)
  have rowsLive (t : Table) (ht : t ∈ ts) : t.2 ≠ [] := by
    obtain ⟨es,sub,small,_,correct⟩ := lifted_description uniform ht
    obtain ⟨a,_,localModel⟩ := extend_two_blocks uniform expands (base := ∅) (requested := es)
      (by simp) sub (by simp) small (a := fun _ => false) (by simp [Coloring])
    obtain ⟨w,used,_⟩ := (correct a).mpr localModel
    exact List.ne_nil_of_mem used
  refine ⟨(advance_fixed_iff ts).mpr ?_,Bool.eq_false_iff.mpr ?_⟩
  · intro t ht w hw
    let a := value t.1 w
    refine ⟨(ScopeConsistency.supported_exact ..).mpr ?_,?_⟩
    · intro u hu
      obtain ⟨L,hL,sL,nsL,localL⟩ := lifted_description uniform ht
      obtain ⟨R,hR,sR,_,localR⟩ := lifted_description uniform hu
      obtain ⟨b,same,modelR⟩ := extend_two_blocks uniform expands hL hR sL sR
        ((localL a).mp ⟨w,hw,fun _ _ => rfl⟩)
      obtain ⟨z,hz,read⟩ := (localR b).mpr modelR
      refine ⟨z,hz,(ScopeConsistency.agrees_exact ..).mpr (fun v hv inR => ?_)⟩
      exact (same v (nsL ▸ List.mem_toFinset.mpr hv)).symm.trans (read v inR).symm
    · obtain ⟨b,model,same⟩ := (board_exact ts a).mpr (fun u hu => free u hu a)
      exact (testWord_exact ..).mpr ⟨b,model,fun v _ => same v⟩
  · intro dead
    obtain ⟨t,ht,isEmpty⟩ := List.any_eq_true.mp dead
    exact rowsLive t ht (List.isEmpty_iff.mp isEmpty)

theorem feedback_incomplete : ∃ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) ∧ ¬f.Satisfiable ∧
    rejectEarly (ScopeConsistency.tables f) = false := by
  obtain ⟨edges,uniform,expansion,bad⟩ := NAE.SparseConstruction.exists_expanding_uncolorable 4
  refine ⟨NAE.encode edges,fun r hr => ((NAE.uniform_encode edges uniform r hr).1).le,?_,?_⟩
  · rintro ⟨a,model⟩
    exact bad ⟨a,NAE.eval_encode.mp model⟩
  · obtain ⟨fixed,alive⟩ := expanded_nae_fixed uniform expansion
    rw [rejectEarly_exact,reject,close,Function.iterate_fixed fixed]
    exact alive

end CanonicalResidual.ScopeAffineFeedback
