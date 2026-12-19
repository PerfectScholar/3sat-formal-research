import ResidualScopeQuadraticTwoLeaf
import ResidualScopeQuadraticLeafHull
import ResidualScopeQuadraticMomentsBarrier

/-! Full quadratic local hulls of any fixed block size reduce to the same edge equations. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity

private theorem third_vertex {e : Finset Nat} (size : e.card = 3)
    {u v : Nat} (hu : u ∈ e) (hv : v ∈ e) (uv : u ≠ v) :
    ∃ p ∈ e, p ≠ u ∧ p ≠ v ∧ e = {p,u,v} := by
  let rest := (e.erase u).erase v
  have keepV : v ∈ e.erase u := Finset.mem_erase.mpr ⟨uv.symm,hv⟩
  have one : rest.card = 1 := by
    simp only [rest,Finset.card_erase_of_mem keepV,Finset.card_erase_of_mem hu,size]
  obtain ⟨p,shape⟩ := Finset.card_eq_one.mp one
  obtain ⟨pv,left⟩ := Finset.mem_erase.mp (show p ∈ rest by simp [shape])
  obtain ⟨pu,hp⟩ := Finset.mem_erase.mp left
  refine ⟨p,hp,pu,pv,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hp,Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩⟩
  · rw [size]
    simp [pu,pv,uv]

private theorem erase_restore {d : Finset Nat} {u v : Nat} (hu : u ∈ d) (hv : v ∈ d) :
    insert u (insert v ((d.erase u).erase v)) = d := by
  ext i
  simp only [Finset.mem_insert,Finset.mem_erase]
  by_cases iu : i = u
  · subst i
    simp [hu]
  · by_cases iv : i = v
    · subst i
      simp [hv]
    · simp [iu,iv]

private theorem directions_of_sparse {es : Hypergraph} (uniform : ThreeUniform es)
    (expands : LargeUnions es es.card) (x : Nat) :
    ∃ a : Point, ∀ b, Coloring es (Function.update a x b) := by
  obtain ⟨a,_,colors⟩ := direction_with_pin uniform expands x x false
  refine ⟨a,fun b => ?_⟩
  convert colors b using 1
  funext v
  by_cases eq : v = x
  · subst v
    simp [PhaseJoin.AffineCoordinateSpan.setBit]
  · simp [PhaseJoin.AffineCoordinateSpan.setBit,eq]

theorem domain_hull_of_equations {es : Hypergraph} (uniform : ThreeUniform es)
    (expands : LargeUnions es es.card) (d : Finset Nat) (cover : es.biUnion id ⊆ d)
    (m : Nat → Bool) (sat : (equations (encode es)).Holds m) : DomainHull es d m := by
  classical
  induction es using Finset.strongInductionOn generalizing d with
  | _ es ih =>
    by_cases live : es.Nonempty
    · obtain ⟨e,he,u,hu,v,hv,ne,uOff,vOff⟩ := two_private_vertices uniform
        (expands es (fun _ h => h) live le_rfl)
      obtain ⟨p,hp,pu,pv,edgeShape⟩ := third_vertex (uniform e he) hu hv ne
      let rest := es.erase e
      let small := (d.erase u).erase v
      have sub : rest ⊆ es := Finset.erase_subset _ _
      have restShape : ThreeUniform rest := fun q hq => uniform q (sub hq)
      have restExpand : LargeUnions rest rest.card := fun q hq neQ size =>
        expands q (hq.trans sub) neQ (size.trans (Finset.card_le_card sub))
      have restCover : rest.biUnion id ⊆ small := by
        intro z h
        have oldDom : z ∈ es.biUnion id := by
          obtain ⟨q,hq,inQ⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_biUnion.mpr ⟨q,sub hq,inQ⟩
        exact Finset.mem_erase.mpr ⟨fun eq => vOff (eq ▸ h),
          Finset.mem_erase.mpr ⟨fun eq => uOff (eq ▸ h),cover oldDom⟩⟩
      have restSat : (equations (encode rest)).Holds m :=
        (edge_eqs restShape).mpr (fun q hq => (edge_eqs uniform).mp sat q (sub hq))
      have old := ih rest (Finset.erase_ssubset he) restShape restExpand small restCover restSat
      have pIn : p ∈ small := Finset.mem_erase.mpr ⟨pv,
        Finset.mem_erase.mpr ⟨pu,cover (Finset.mem_biUnion.mpr ⟨e,he,hp⟩)⟩⟩
      have uIn : u ∈ d := cover (Finset.mem_biUnion.mpr ⟨e,he,hu⟩)
      have vIn : v ∈ d := cover (Finset.mem_biUnion.mpr ⟨e,he,hv⟩)
      have uFresh : u ∉ small := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have vFresh : v ∉ small := Finset.notMem_erase _ _
      have fixed : (edgeEquation ({p,u,v} : Finset Nat)).Holds m :=
        edgeShape ▸ (edge_eqs uniform).mp sat e he
      have step := leaf_extension restCover pIn uFresh vFresh ne
        (fun x _ => directions_of_sparse restShape restExpand x) old fixed
      rw [erase_restore uIn vIn,← edgeShape,Finset.insert_erase he] at step
      exact step
    · obtain rfl : es = ∅ := Finset.not_nonempty_iff_eq_empty.mp live
      exact unconstrained_hull d m

theorem full_hull_exact_any_block {edges block : Hypergraph} {cap : Nat}
    (uniform : ThreeUniform edges) (expands : LargeUnions edges cap)
    (sub : block ⊆ edges) (small : block.card ≤ cap) (m : Nat → Bool) :
    FullHull block m ↔ (equations (encode block)).Holds m := by
  have shape : ThreeUniform block := fun e he => uniform e (sub he)
  have locally : LargeUnions block block.card :=
    fun q hq ne size => expands q (hq.trans sub) ne (size.trans small)
  refine ⟨equations_of_full_hull shape,fun model => ?_⟩
  obtain ⟨ws,odd,valid,match_⟩ := domain_hull_of_equations shape locally _ (fun _ h => h) m model
  exact ⟨ws,odd,valid,fun x hx y hy => match_ (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)⟩

theorem restrict_moments {es block : Hypergraph} (uniform : ThreeUniform es) (part : block ⊆ es)
    {m : Nat → Bool} (model : (equations (encode es)).Holds m) :
    (equations (encode block)).Holds m :=
  (edge_eqs (fun e he => uniform e (part he))).mpr (fun e he => (edge_eqs uniform).mp model e (part he))

theorem all_block_hulls_exact {es : Hypergraph} {cap : Nat} (positive : 1 ≤ cap)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (m : Nat → Bool) :
    (∀ block ⊆ es, block.card ≤ cap → FullHull block m) ↔ (equations (encode es)).Holds m := by
  constructor
  · intro every
    apply (edge_eqs uniform).mpr
    intro e he
    have sub : ({e} : Hypergraph) ⊆ es := Finset.singleton_subset_iff.mpr he
    have size : ({e} : Hypergraph).card ≤ cap := by simpa using positive
    have own := (full_hull_exact_any_block uniform expands sub size m).mp (every {e} sub size)
    exact (edge_eqs (fun v hv => uniform v (sub hv))).mp own e (by simp)
  · exact fun model block sub size =>
      (full_hull_exact_any_block uniform expands sub size m).mpr (restrict_moments uniform sub model)

theorem all_hulls_existing_check {es : Hypergraph} {cap : Nat} (positive : 1 ≤ cap)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) :
    (∃ m, ∀ block ⊆ es, block.card ≤ cap → FullHull block m) ↔ refutes (encode es) = false := by
  have eq : (∃ m, ∀ block ⊆ es, block.card ≤ cap → FullHull block m) ↔
      XORSAT.Satisfiable (equations (encode es)) :=
    exists_congr (all_block_hulls_exact positive uniform expands)
  rw [eq,← XORSAT.solve_eq_true_iff]
  cases h : XORSAT.solve (equations (encode es)) <;> simp [refutes,h]

theorem anchored_all_hulls_iff_rigid {es : Hypergraph} {cap : Nat} (two : 2 ≤ cap)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (s : Finset Nat) (a : Point) :
    (∃ m, Anchored s a m ∧ (∀ block ⊆ es, block.card ≤ cap → FullHull block m)) ↔
      ∃ b, Agrees s a b ∧ ∀ e ∈ es, Rigid s e → Mixed e b := by
  have old := anchored_iff_rigid uniform
    (fun e he f hf ne => pair_overlap_of_expand uniform expands two he hf ne) s a
  have full := all_block_hulls_exact (by omega : 1 ≤ cap) uniform expands
  constructor
  · rintro ⟨m,pins,hulls⟩
    exact old.mp ⟨m,(full m).mp hulls,pins⟩
  · intro rigid
    obtain ⟨m,model,pins⟩ := old.mpr rigid
    exact ⟨m,pins,(full m).mpr model⟩

theorem two_supported_all_hulls {es : Hypergraph} {cap : Nat} (two : 2 ≤ cap)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (s : Finset Nat) (a : Point)
    (local_ : ∀ block ⊆ es, block.card ≤ 2 → ∃ b, Agrees s a b ∧ Coloring block b) :
    ∃ m, Anchored s a m ∧ ∀ block ⊆ es, block.card ≤ cap → FullHull block m :=
  (anchored_all_hulls_iff_rigid two uniform expands s a).mpr (rigid_extension_of_two s a local_)

theorem sparse_anchors_all_blocks {es base : Hypergraph} {cap : Nat}
    (uniform : ThreeUniform es) (expands : LargeUnions es (max 4 cap)) (part : base ⊆ es)
    (small : base.card ≤ 2) {a : Nat → Bool} (color : Coloring base a) :
    ∃ m, Anchored (base.biUnion id) a m ∧
      ∀ block ⊆ es, block.card ≤ cap → FullHull block m := by
  have four : LargeUnions es 4 := fun _ h live few => expands _ h live (few.trans (le_max_left _ _))
  have wide : LargeUnions es cap := fun _ h live few => expands _ h live (few.trans (le_max_right _ _))
  obtain ⟨m,model,anchors⟩ := expanded_anchor_extends uniform four part small color
  exact ⟨m,anchors,fun block hb few =>
    (full_hull_exact_any_block uniform wide hb few m).mpr (restrict_moments uniform hb model)⟩

theorem unsat_all_bounded_hulls (cap : Nat) :
    ∃ es : Hypergraph, ThreeUniform es ∧ LargeUnions es (max 4 cap) ∧
      (∀ r ∈ encode es, r.length = 3) ∧ ¬ (encode es).Satisfiable ∧
      (∃ m, ∀ block ⊆ es, block.card ≤ cap → FullHull block m) ∧
      ∀ base ⊆ es, base.card ≤ 2 → ∀ a, Coloring base a →
        ∃ m, Anchored (base.biUnion id) a m ∧ ∀ block ⊆ es, block.card ≤ cap → FullHull block m := by
  obtain ⟨es,uniform,expands,bad⟩ := SparseConstruction.exists_expanding_uncolorable (max 4 cap)
  obtain ⟨m,_,all⟩ := sparse_anchors_all_blocks uniform expands (base := ∅)
    (by simp) (by simp) (a := fun _ => false) (by simp [Coloring])
  refine ⟨es,uniform,expands,fun r used => (uniform_encode _ uniform r used).1,?_,⟨m,all⟩,
    fun _ part small _ color => sparse_anchors_all_blocks uniform expands part small color⟩
  rintro ⟨a,model⟩
  exact bad ⟨a,eval_encode.mp model⟩

end CanonicalResidual.NAE.QuadraticMoments
