import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointLocalPositionsSparseColour

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions.Sparse

open ColourApexFold (Edge adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Loopless)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 16500
set_option maxHeartbeats 2250000

noncomputable section

private theorem low_degree_of_edge_bound {G : SimpleGraph Nat} {t : Finset Nat}
    (nonempty : t.Nonempty) (edgeCount : (edgesOn G t).card ≤ t.card+1) :
    ∃ x ∈ t,(nearIn G t x).card ≤ 2 := by
  classical
  by_cases small : t.card ≤ 2
  · have included : nearIn G t nonempty.choose ⊆ t := fun _ used => (mem_nearIn.mp used).1
    exact ⟨nonempty.choose,nonempty.choose_spec,(Finset.card_le_card included).trans small⟩
  · let H := G.induce (↑t : Set Nat)
    by_contra! large
    have lower : ∀ v : (↑t : Set Nat), (3 : Nat) ≤ H.degree v := by
      intro v
      have enough := large v.val v.property
      rw [degree_count_induced] at enough
      exact enough
    have total : (∑ _ : (↑t : Set Nat), (3 : Nat)) ≤ ∑ v, H.degree v :=
      Finset.sum_le_sum (fun v _ => lower v)
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at total
    have bound : 3*t.card ≤ 2*(edgesOn G t).card := by
      rw [edge_count_induced]
      simpa [H,Nat.mul_comm] using total
    omega

private theorem three_colour_under_bound {G : SimpleGraph Nat} (s : Finset Nat)
    (bounded : ∀ t ⊆ s, t.Nonempty → (edgesOn G t).card ≤ t.card+1) :
    ∃ p, ProperOn G (↑s : Set Nat) p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · subst s
      exact ⟨fun _ => 0,by simp [ProperOn]⟩
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨x,live,low⟩ := low_degree_of_edge_bound nonempty (bounded s (fun _ a => a) nonempty)
    have sub : s.erase x ⊆ s := Finset.erase_subset _ _
    obtain ⟨before,good⟩ := ih (s.erase x) (Finset.erase_ssubset live)
      (fun t incl => bounded t (incl.trans sub))
    have lowRemaining : (nearIn G (s.erase x) x).card ≤ 2 := by
      apply (Finset.card_le_card ?_).trans low
      intro y used
      obtain ⟨seen,edge⟩ := mem_nearIn.mp used
      exact mem_nearIn.mpr ⟨sub seen,edge⟩
    obtain ⟨p,fit,_⟩ := add_vertex_three_colour (Finset.notMem_erase x s) lowRemaining good
    exact ⟨p,Finset.insert_erase live ▸ fit⟩

private def foldName (merge : Option Edge) (v : Nat) : Nat :=
  match merge with
  | none => v
  | some (a,b) => if v = b then a else v

private theorem collapse_cases {a b x y : Nat} (distinct : x ≠ y)
    (same : foldName (some (a,b)) x = foldName (some (a,b)) y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hx : x = b <;> by_cases hy : y = b
  · exact (distinct (hx.trans hy.symm)).elim
  · exact .inr ⟨hx,(by simpa [foldName,hx,hy] using same.symm)⟩
  · exact .inl ⟨(by simpa [foldName,hx,hy] using same),hy⟩
  · exact (distinct (by simpa [foldName,hx,hy] using same)).elim

private def changedGraph (G : SimpleGraph Nat) (s : Finset Nat)
    (extra : Finset (Sym2 Nat)) (merge : Option Edge) : SimpleGraph Nat :=
  SimpleGraph.fromEdgeSet (↑((edgesOn G s ∪ extra).image (Sym2.map (foldName merge))) : Set (Sym2 Nat))

private theorem changed_bound {G : SimpleGraph Nat} (sparse : SparseUpTo G 20)
    {s : Finset Nat} (size : s.card ≤ 20) {extra : Finset (Sym2 Nat)}
    (merge : Option Edge) (budget : extra.card + merge.toList.length ≤ 2)
    {t : Finset Nat} (inside : t ⊆ s.image (foldName merge)) (nonempty : t.Nonempty) :
    (edgesOn (changedGraph G s extra merge) t).card ≤ t.card+1 := by
  classical
  let before := s.filter (fun v => foldName merge v ∈ t)
  have preSize : before.card ≤ t.card + merge.toList.length := by
    cases merge with
    | none =>
      have sub : before ⊆ t := fun _ v => (Finset.mem_filter.mp v).2
      simpa using Finset.card_le_card sub
    | some e =>
      have sub : before ⊆ insert e.2 t := by
        intro x used
        have imageIn : foldName (some e) x ∈ t := (Finset.mem_filter.mp used).2
        by_cases eq : x = e.2
        · exact Finset.mem_insert.mpr (.inl eq)
        · exact Finset.mem_insert_of_mem (by simpa [foldName,eq] using imageIn)
      exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have subsetSource : before ⊆ s := Finset.filter_subset _ _
  have preSmall : before.card ≤ 20 := (Finset.card_le_card subsetSource).trans size
  have preLive : before.Nonempty := by
    obtain ⟨v,live⟩ := nonempty
    obtain ⟨x,xIn,fwd⟩ := Finset.mem_image.mp (inside live)
    exact ⟨x,Finset.mem_filter.mpr ⟨xIn,fwd.symm ▸ live⟩⟩
  have fitted : edgesOn (changedGraph G s extra merge) t ⊆
      (edgesOn G before ∪ extra).image (Sym2.map (foldName merge)) := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro found
      obtain ⟨hu,hv,link⟩ := mem_edgesOn.mp found
      obtain ⟨has,_⟩ := (SimpleGraph.fromEdgeSet_adj _).mp link
      obtain ⟨old,beforeEdit,eq⟩ := Finset.mem_image.mp has
      induction old using Sym2.ind with
      | h a b =>
        refine Finset.mem_image.mpr ⟨s(a,b),?_,eq⟩
        rcases Finset.mem_union.mp beforeEdit with oldGraph | added
        · obtain ⟨aIn,bIn,edge⟩ := mem_edgesOn.mp oldGraph
          have mapped : s(foldName merge a,foldName merge b) = s(u,v) := eq
          have atT : foldName merge a ∈ t ∧ foldName merge b ∈ t := by
            rcases Sym2.eq_iff.mp mapped with ⟨first,last⟩ | ⟨first,last⟩
            · exact ⟨first.symm ▸ hu,last.symm ▸ hv⟩
            · exact ⟨first.symm ▸ hv,last.symm ▸ hu⟩
          exact Finset.mem_union_left _ (mem_edgesOn.mpr
            ⟨Finset.mem_filter.mpr ⟨aIn,atT.1⟩,Finset.mem_filter.mpr ⟨bIn,atT.2⟩,edge⟩)
        · exact Finset.mem_union_right _ added
  have imageSize := (Finset.card_le_card fitted).trans
    (Finset.card_image_le.trans (Finset.card_union_le (edgesOn G before) extra))
  have old := sparse before preLive preSmall
  omega

/-- Two inequality edges, or one identification and one inequality edge, fit within the
three-colour edge budget of a forest, provided no required inequality is collapsed. -/
theorem three_colour_after_edits {G : SimpleGraph Nat} (sparse : SparseUpTo G 20)
    {s : Finset Nat} (size : s.card ≤ 20) {extra : Finset (Sym2 Nat)} (inScope : extra ⊆ s.sym2)
    (merge : Option Edge) (budget : extra.card + merge.toList.length ≤ 2)
    (keeps : ∀ a b : Nat, s(a,b) ∈ edgesOn G s ∪ extra → foldName merge a ≠ foldName merge b) :
    ∃ p, ProperOn G (↑s : Set Nat) p ∧
      (∀ a b, s(a,b) ∈ extra → p a ≠ p b) ∧
      (∀ e ∈ merge.toList,p e.1 = p e.2) := by
  classical
  let H := changedGraph G s extra merge
  obtain ⟨q,model⟩ := three_colour_under_bound (G := H) (s.image (foldName merge))
    (fun _ inside live => changed_bound sparse size merge budget inside live)
  let p := q ∘ foldName merge
  have separates {a b : Nat} (aIn : a ∈ s) (bIn : b ∈ s) (used : s(a,b) ∈ edgesOn G s ∪ extra) :
      p a ≠ p b := by
    have edge : H.Adj (foldName merge a) (foldName merge b) :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_image.mpr ⟨s(a,b),used,rfl⟩,keeps a b used⟩
    exact model _ (Finset.mem_image_of_mem _ aIn) _ (Finset.mem_image_of_mem _ bIn) edge
  refine ⟨p,fun a aIn b bIn near => separates aIn bIn (Finset.mem_union_left _ (mem_edgesOn.mpr
    ⟨aIn,bIn,near⟩)),fun a b used => ?_,?_⟩
  · obtain ⟨aIn,bIn⟩ := Finset.mk_mem_sym2_iff.mp (inScope used)
    exact separates aIn bIn (Finset.mem_union_right _ used)
  · cases merge with
    | none => intro e impossible; cases impossible
    | some edge =>
      rintro e used
      obtain rfl := List.mem_singleton.mp used
      simp [p,foldName]

private theorem choose_local_seed {g : ColourGraph} (loopless : Loopless g)
    (sparse : SparseUpTo (asSimple g loopless) 20) {pts : Finset Nat} (width : pts.card ≤ 4)
    (t : Test) (covers : support t ⊆ pts) {extra : Finset (Sym2 Nat)}
    (few : extra.card ≤ 1) (named : extra ⊆ pts.sym2)
    (noLoops : ∀ u v, s(u,v) ∈ extra → u ≠ v)
    (eligible : if t.1 then ¬ (asSimple g loopless).Adj t.2.1 t.2.2 ∧ s(t.2.1,t.2.2) ∉ extra
      else t.2.1 ≠ t.2.2) :
    ∃ p, (strategyOfSparse loopless sparse).position pts p ∧
      (∀ u v, s(u,v) ∈ extra → p u ≠ p v) ∧ readsTest p (other t) := by
  classical
  let G := asSimple g loopless
  obtain ⟨whole,exactHull,small⟩ := hull_finite_and_small sparse (width.trans (by decide))
  have included : pts ⊆ whole := by
    intro x used
    have onHull : x ∈ hull G pts := in_hull used
    rwa [← exactHull] at onHull
  have here : extra ⊆ whole.sym2 := by
    intro edge
    induction edge using Sym2.ind with
    | h u v =>
      intro used
      obtain ⟨hu,hv⟩ := Finset.mk_mem_sym2_iff.mp (named used)
      exact Finset.mk_mem_sym2_iff.mpr ⟨included hu,included hv⟩
  have size := small.trans (by decide : 19 ≤ 20)
  obtain ⟨kind,a,b⟩ := t
  have aIn : a ∈ whole := included (covers (by simp [support]))
  have bIn : b ∈ whole := included (covers (by simp [support]))
  cases kind with
  | false =>
    have different : a ≠ b := eligible
    let tests := insert s(a,b) extra
    have inNames : tests ⊆ whole.sym2 := by
      intro e used
      rcases Finset.mem_insert.mp used with rfl | old
      · exact Finset.mk_mem_sym2_iff.mpr ⟨aIn,bIn⟩
      · exact here old
    have budget : tests.card + (none : Option Edge).toList.length ≤ 2 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right few 1)
    have keeps : ∀ u v, s(u,v) ∈ edgesOn G whole ∪ tests → foldName none u ≠ foldName none v := by
      intro u v used
      change u ≠ v
      rcases Finset.mem_union.mp used with edge | asked
      · exact (mem_edgesOn.mp edge).2.2.ne
      · rcases Finset.mem_insert.mp asked with special | old
        · rcases Sym2.eq_iff.mp special with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact different
          · exact different.symm
        · exact noLoops u v old
    obtain ⟨p,fit,allDiff,_⟩ := three_colour_after_edits sparse size inNames none budget keeps
    refine ⟨p,?_,fun u v used => allDiff u v (Finset.mem_insert_of_mem used),allDiff a b (Finset.mem_insert_self _ _)⟩
    change ProperOn G (hull G pts) p
    rwa [← exactHull]
  | true =>
    change ¬ G.Adj a b ∧ s(a,b) ∉ extra at eligible
    have forbidden : s(a,b) ∉ edgesOn G whole ∪ extra := by
      intro used
      rcases Finset.mem_union.mp used with old | added
      · exact eligible.1 (mem_edgesOn.mp old).2.2
      · exact eligible.2 added
    have budget : extra.card + (some ((a,b) : Edge)).toList.length ≤ 2 := Nat.add_le_add_right few 1
    have keeps : ∀ u v, s(u,v) ∈ edgesOn G whole ∪ extra →
        foldName (some (a,b)) u ≠ foldName (some (a,b)) v := by
      intro u v used merged
      have distinct : u ≠ v := (Finset.mem_union.mp used).elim
        (fun seen => (mem_edgesOn.mp seen).2.2.ne) (noLoops u v)
      have same : s(u,v) = s(a,b) := Sym2.eq_iff.mpr (collapse_cases distinct merged)
      exact forbidden (same ▸ used)
    obtain ⟨p,fit,allDiff,joined⟩ := three_colour_after_edits sparse size here (some (a,b)) budget keeps
    refine ⟨p,?_,allDiff,joined (a,b) List.mem_cons_self⟩
    change ProperOn G (hull G pts) p
    rwa [← exactHull]

theorem seedsOfSparse {g : ColourGraph} (loopless : Loopless g)
    (sparse : SparseUpTo (asSimple g loopless) 20) : SeedOptions (strategyOfSparse loopless sparse) where
  empty := strategyOfSparse_empty loopless sparse
  single := by
    intro t needed
    have testReady : if t.1 then ¬ (asSimple g loopless).Adj t.2.1 t.2.2 ∧ s(t.2.1,t.2.2) ∉ (∅ : Finset (Sym2 Nat))
        else t.2.1 ≠ t.2.2 := by
      obtain ⟨kind,a,b⟩ := t
      cases kind
      · exact needed
      · exact ⟨needed,Finset.notMem_empty _⟩
    obtain ⟨p,position,_,holds⟩ := choose_local_seed loopless sparse ((support_card t).trans (by decide))
      t (fun _ live => live) (by simp) (Finset.empty_subset _) (fun _ _ used => (Finset.notMem_empty _ used).elim) testReady
    exact ⟨p,position,holds⟩
  withEdge := by
    intro e available t needed
    let pts := support (true,e) ∪ support t
    let edges := ({s(e.1,e.2)} : Finset (Sym2 Nat))
    have distinct : e.1 ≠ e.2 := Nat.ne_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp available).1)
    have noLoops (u v : Nat) (used : s(u,v) ∈ edges) : u ≠ v := by
      have key := Finset.mem_singleton.mp used
      rcases Sym2.eq_iff.mp key with ⟨left,right⟩ | ⟨left,right⟩
      · exact fun eq => distinct (left.symm.trans (eq.trans right))
      · exact fun eq => distinct (right.symm.trans (eq.symm.trans left))
    have size : pts.card ≤ 4 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (support_card _) (support_card _))
    have named : edges ⊆ pts.sym2 := by
      intro k used
      obtain rfl := Finset.mem_singleton.mp used
      apply Finset.mk_mem_sym2_iff.mpr
      exact ⟨Finset.mem_union_left _ (by simp [support]),Finset.mem_union_left _ (by simp [support])⟩
    have testReady : if t.1 then ¬ (asSimple g loopless).Adj t.2.1 t.2.2 ∧ s(t.2.1,t.2.2) ∉ edges
        else t.2.1 ≠ t.2.2 := by
      obtain ⟨kind,a,b⟩ := t
      cases kind with
      | false => exact needed
      | true =>
        change ¬ adjacent (EdgeClosure.closeEdge g e) a b = true at needed
        refine ⟨?_,?_⟩
        · intro old
          have oriented := (adjacent_iff.mp old).imp (List.mem_cons_of_mem e) (List.mem_cons_of_mem e)
          exact needed (adjacent_iff.mpr oriented)
        · intro used
          rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp used) with ⟨left,right⟩ | ⟨left,right⟩
          · exact needed (adjacent_iff.mpr (.inl (List.mem_cons.mpr (.inl (Prod.ext left right)))))
          · exact needed (adjacent_iff.mpr (.inr (List.mem_cons.mpr (.inl (Prod.ext right left)))))
    obtain ⟨p,position,edgesFit,other⟩ := choose_local_seed loopless sparse size t Finset.subset_union_right
      (Finset.card_singleton _).le named noLoops testReady
    exact ⟨p,position,edgesFit e.1 e.2 (Finset.mem_singleton_self _),other⟩

theorem long_cycles_free {g : ColourGraph} (loopless : Loopless g)
    (long : LongCycles (asSimple g loopless) 20) : ColourApexFold.ShortCycleFree g := by
  let G := asSimple g loopless
  refine ⟨loopless,?_,?_⟩
  · intro a b c ab bc ca
    have e1 : G.Adj a b := ab
    have e2 : G.Adj b c := bc
    have e3 : G.Adj c a := ca
    let tail : G.Walk b a := .cons e2 (.cons e3 .nil)
    have cycle : (SimpleGraph.Walk.cons e1 tail).IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff tail e1).mpr
      exact ⟨by simp [tail,SimpleGraph.Walk.isPath_def,e2.ne,e3.ne,e1.ne.symm],
        by simp [tail,e1.ne,e2.ne,e1.ne.symm,e3.ne.symm]⟩
    have limit := long a (.cons e1 tail) cycle
    simp [tail] at limit
  · intro a b c d ac bd ab bc cd da
    have e1 : G.Adj a b := ab
    have e2 : G.Adj b c := bc
    have e3 : G.Adj c d := cd
    have e4 : G.Adj d a := da
    let tail : G.Walk b a := .cons e2 (.cons e3 (.cons e4 .nil))
    have cycle : (SimpleGraph.Walk.cons e1 tail).IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff tail e1).mpr
      exact ⟨by simp [tail,SimpleGraph.Walk.isPath_def,bd,ac.symm,e2.ne,e3.ne,e4.ne,e1.ne.symm],
        by simp [tail,ac,bd,e1.ne,e2.ne,e1.ne.symm,e4.ne.symm]⟩
    have limit := long a (.cons e1 tail) cycle
    simp [tail] at limit

private theorem large_degree_incident {g : ColourGraph} {cap : Nat}
    (degree : ShortCycles.LargeDegree g cap) : Incident g := by
  intro v live
  have nonempty : ColourApexFold.TwoPortProjection.Discovery.neighbours g v ≠ [] := by
    have lower := degree v live
    intro none
    rw [none,List.length_nil] at lower
    omega
  obtain ⟨u,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
  rcases adjacent_iff.mp (ColourApexFold.TwoPortProjection.Discovery.mem_neighbours.mp seen).2.2 with forward | back
  · exact ⟨(v,u),forward,Or.inl rfl⟩
  · exact ⟨(u,v),back,Or.inr rfl⟩

theorem long_cycles_raw_pending {g : ColourGraph} {cap : Nat} (scope : ColourApexFold.SquareParityPadding.Scoped g)
    (loopless : Loopless g) (degree : ShortCycles.LargeDegree g cap)
    (long : LongCycles (asSimple g loopless) 20) :
    EdgeClosure.Saturation.solveCNF cap (rawColourQuery g) = none :=
  local_strategy_leaves_raw_pending _ (seedsOfSparse loopless (long_cycles_sparse long)) scope
    (long_cycles_free loopless long) degree (large_degree_incident degree)

theorem long_cycles_uncolourable_example {g : ColourGraph} {cap : Nat}
    (scope : ColourApexFold.SquareParityPadding.Scoped g) (loopless : Loopless g)
    (degree : ShortCycles.LargeDegree g cap) (long : LongCycles (asSimple g loopless) 20)
    (negative : ¬ ColourApexFold.Colourable g 3) :
    (¬ (rawColourQuery g).Satisfiable) ∧ EdgeClosure.Saturation.solveCNF cap (rawColourQuery g) = none :=
  ⟨(fun sat => negative ((colour_query_exact scope loopless).mp ((raw_colour_query_exact g).mp sat))),
    long_cycles_raw_pending scope loopless degree long⟩

#print axioms long_cycles_sparse
#print axioms hull_finite_and_small
#print axioms extend_three_colour
#print axioms strategyOfSparse
#print axioms three_colour_after_edits
#print axioms seedsOfSparse
#print axioms long_cycles_free
#print axioms long_cycles_raw_pending
#print axioms long_cycles_uncolourable_example

end

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions.Sparse
