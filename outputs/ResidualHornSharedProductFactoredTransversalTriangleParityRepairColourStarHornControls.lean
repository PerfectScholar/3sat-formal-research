import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Proper Colourable adjacent adjacent_iff adjacent_symm induced_adjacent)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.TwoPortProjection (exterior exterior_member restrict_exterior)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 18000
set_option maxHeartbeats 3700000

theorem remove_degree_three {g : ColourGraph} {x a b c : Nat} (center : x ∈ g.1)
    (first : a ∈ (exterior g [x]).1) (second : b ∈ (exterior g [x]).1) (third : c ∈ (exterior g [x]).1)
    (edges : ∀ v ∈ g.1, adjacent g x v = true ↔ v = a ∨ v = b ∨ v = c)
    (outside : Nat → Color) :
    (Proper (exterior g [x]) outside ∧ ∃ d : Color,d ≠ outside a ∧ d ≠ outside b ∧ d ≠ outside c) ↔
      ∃ f : Nat → Color,Proper g f ∧ ∀ v ∈ (exterior g [x]).1,f v = outside v := by
  have retained {v : Nat} (used : v ∈ (exterior g [x]).1) : v ∈ g.1 ∧ v ≠ x := by
    simpa using exterior_member.mp used
  constructor
  · rintro ⟨fit,d,dx,dy,dz⟩
    let paint (v : Nat) : Color := if v = x then d else outside v
    have preserves (v : Nat) (used : v ∈ (exterior g [x]).1) : paint v = outside v := by
      simp [paint,(retained used).2]
    have centreEdge (v : Nat) (used : v ∈ g.1) (link : adjacent g x v = true) :
        paint x ≠ paint v := by
      rcases (edges v used).mp link with rfl | rfl | rfl
      · simpa [paint,(retained first).2] using dx
      · simpa [paint,(retained second).2] using dy
      · simpa [paint,(retained third).2] using dz
    refine ⟨paint,?_,preserves⟩
    intro u hu v hv link
    by_cases uc : u = x
    · subst u
      exact centreEdge v hv link
    by_cases vc : v = x
    · subst v
      exact (centreEdge u hu ((adjacent_symm g _ _).trans link)).symm
    have useU : u ∈ (exterior g [x]).1 := exterior_member.mpr ⟨hu,by simpa using uc⟩
    have useV : v ∈ (exterior g [x]).1 := exterior_member.mpr ⟨hv,by simpa using vc⟩
    rw [preserves _ useU,preserves _ useV]
    exact fit _ useU _ useV ((induced_adjacent (g := g) useU useV).trans link)
  · rintro ⟨paint,fit,preserves⟩
    refine ⟨?_,paint x,?_,?_,?_⟩
    · intro u hu v hv link
      rw [← preserves u hu,← preserves v hv]
      exact restrict_exterior fit u hu v hv link
    · rw [← preserves a first]
      exact fit x center a (retained first).1 ((edges a (retained first).1).mpr (Or.inl rfl))
    · rw [← preserves b second]
      exact fit x center b (retained second).1 ((edges b (retained second).1).mpr (Or.inr (Or.inl rfl)))
    · rw [← preserves c third]
      exact fit x center c (retained third).1 ((edges c (retained third).1).mpr (Or.inr (Or.inr rfl)))

theorem board_edge_fact {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {u v : Nat} (edge : (u,v) ∈ g.2) : a (atom true u v) = true := by
  have used : ([],some (atom true u v)) ∈ rules g :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(u,v),edge,by simp [across]⟩))
  exact (board_exact g a).mp model _ used (by simp)

theorem board_same_symm {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1)
    (equal : a (atom false u v) = true) : a (atom false v u) = true := by
  have used : ([atom false u v],some (atom false v u)) ∈ rules g :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(u,v),mem_pairs.mpr ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv⟩,
        by simp [symmetric]⟩)))
  exact (board_exact g a).mp model _ used (by simpa using equal)

theorem board_transfer_diff {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {u v w : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) (hw : w ∈ g.1)
    (equal : a (atom false u v) = true) (other : a (atom true v w) = true) :
    a (atom true u w) = true := by
  have used : ([atom false u v,atom true v w],some (atom true u w)) ∈ rules g :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(u,v,w),mem_triples.mpr
        ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv,List.mem_dedup.mpr hw⟩,by simp [tripleRules]⟩))))
  exact (board_exact g a).mp model _ used (by simp [equal,other])

theorem board_star_equal {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {u v w : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) (hw : w ∈ g.1)
    (center : hasStar g (u,v,w) = true) (first : a (atom true u v) = true)
    (last : a (atom true v w) = true) : a (atom false u w) = true := by
  have used : starRule (u,v,w) ∈ rules g :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_triples.mpr
        ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv,List.mem_dedup.mpr hw⟩,center⟩)))))
  exact (board_exact g a).mp model _ used (by simp [starRule,first,last])

theorem board_no_self_diff {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {v : Nat} (hv : v ∈ g.1) : a (atom true v v) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have used : ([atom true v v],none) ∈ rules g :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,List.mem_dedup.mpr hv,by simp [factsAt]⟩)
  have bad := (board_exact g a).mp model _ used (by simpa using yes)
  cases bad

theorem board_refl {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    {v : Nat} (hv : v ∈ g.1) : a (atom false v v) = true := by
  have used : ([],some (atom false v v)) ∈ rules g :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,List.mem_dedup.mpr hv,by simp [factsAt]⟩)
  exact (board_exact g a).mp model _ used (by simp)

private def positive : ColourGraph :=
  ([0,1,2,3,4,5,6],[(0,3),(1,3),(2,3),(0,1),(1,2),(2,6),(4,6),(5,6),(0,4),(4,5)])

private def negative : ColourGraph := (positive.1,(0,5)::positive.2)

private theorem positive_scope : Scoped positive := by
  intro e used
  simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem positive_colourable : Colourable positive 3 := by
  let paint (u : Nat) : Color := if u = 0 ∨ u = 2 ∨ u = 5 then 0 else if u = 1 ∨ u = 4 then 1 else 2
  have onEdge {u v : Nat} (used : (u,v) ∈ positive.2) : paint u ≠ paint v := by
    simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> simp [paint]
  refine ⟨paint,?_⟩
  intro u _ v _ edge
  rcases adjacent_iff.mp edge with uv | vu
  · exact onEdge uv
  · exact (onEdge vu).symm

private theorem first_star_joins {g : ColourGraph} {a : Nat → Bool} (model : (board g).eval a = true)
    (names : g.1 = positive.1)
    (first : (0,1) ∈ g.2) (second : (1,2) ∈ g.2) (centre : hasStar g (0,1,2) = true) :
    a (atom false 0 2) = true :=
  board_star_equal model (names.symm ▸ (by decide : 0 ∈ positive.1))
    (names.symm ▸ (by decide : 1 ∈ positive.1)) (names.symm ▸ (by decide : 2 ∈ positive.1)) centre
    (board_edge_fact model first) (board_edge_fact model second)

theorem cascaded_pair_was_not_edge : adjacent negative 2 4 = false := by decide +kernel

theorem two_stars_refute : reduce negative = none := by
  unfold reduce
  split
  · rename_i accepted
    obtain ⟨_,a,model⟩ := (HornSAT.solve_eq_true_iff _).mp accepted
    have first := first_star_joins model rfl (by decide) (by decide) (by decide)
    have joined := board_same_symm model (by decide : 0 ∈ negative.1) (by decide : 2 ∈ negative.1) first
    have late := board_transfer_diff model (by decide : 2 ∈ negative.1) (by decide : 0 ∈ negative.1)
      (by decide : 4 ∈ negative.1) joined (board_edge_fact model (by decide : (0,4) ∈ negative.2))
    have next := board_star_equal model (by decide : 2 ∈ negative.1) (by decide : 4 ∈ negative.1)
      (by decide : 5 ∈ negative.1) (by decide : hasStar negative (2,4,5) = true) late
      (board_edge_fact model (by decide : (4,5) ∈ negative.2))
    have different := board_transfer_diff model (by decide : 2 ∈ negative.1) (by decide : 0 ∈ negative.1)
      (by decide : 5 ∈ negative.1) joined (board_edge_fact model (by decide : (0,5) ∈ negative.2))
    have same := board_same_symm model (by decide : 2 ∈ negative.1) (by decide : 5 ∈ negative.1) next
    have impossible := board_transfer_diff model (by decide : 5 ∈ negative.1) (by decide : 2 ∈ negative.1)
      (by decide : 5 ∈ negative.1) same different
    rw [board_no_self_diff model (by decide : 5 ∈ negative.1)] at impossible
    cases impossible
  · rfl

theorem positive_merges_named_vertices :
    Colourable (contract positive) 3 ∧
      representative positive (closure positive) 0 = 0 ∧ representative positive (closure positive) 2 = 0 := by
  have sat : (board positive).Satisfiable := by
    obtain ⟨paint,proper⟩ := positive_colourable
    exact ⟨valuation paint,proper_models_board positive_scope proper⟩
  have model := (HornSAT.isLeast_assignment (board_horn positive) sat).1
  have joined := first_star_joins model rfl (by decide) (by decide) (by decide)
  have reflexive := board_refl model (by decide : 0 ∈ positive.1)
  refine ⟨(contract_exact positive_scope).mpr positive_colourable,?_,?_⟩
  · unfold representative
    change ((0 :: [1,2,3,4,5,6]).find? (fun u => HornSAT.assignment (board positive) (atom false u 0))).getD 0 = 0
    simp [reflexive]
  · unfold representative
    change ((0 :: [1,2,3,4,5,6]).find? (fun u => HornSAT.assignment (board positive) (atom false u 2))).getD 2 = 0
    simp [joined]

private theorem strictly_shorter_of_duplicate {g : ColourGraph}
    (duplicated : ¬ (g.1.map (representative g (closure g))).Nodup) :
    (contract g).1.length < g.1.length := by
  let names := g.1.map (representative g (closure g))
  have upper := (List.dedup_sublist names).length_le
  have strict : names.dedup.length < names.length := by
    by_contra fail
    have equal := (List.dedup_sublist names).eq_of_length (by omega)
    have unique : names.Nodup := equal ▸ List.nodup_dedup names
    exact duplicated unique
  have sizes : names.length = g.1.length := by simp [names]
  exact strict.trans_eq sizes

attribute [local irreducible] closure representative contract in
theorem positive_strict_contraction : (contract positive).1.length < positive.1.length := by
  apply strictly_shorter_of_duplicate
  let rep := representative positive (closure positive)
  have known := positive_merges_named_vertices
  intro unique
  change (rep 0 :: rep 1 :: rep 2 :: rep 3 :: rep 4 :: rep 5 :: [rep 6]).Nodup at unique
  have absent := (List.nodup_cons.mp unique).1
  have first : rep 0 = 0 := known.2.1
  have second : rep 2 = 0 := known.2.2
  rw [first,second] at absent
  simp at absent

private theorem raw_rejects_with_certificate (cap : Nat) {f : CNF Nat} {g : ColourGraph}
    (read : readColourGraph (paritySource f) = some g) (refuted : reduce g = none) :
    solveCNF cap f = some false := by
  rw [solveCNF,read,Option.bind_some,solveGraph,refuted]
  rfl

attribute [local irreducible] solveCNF solveGraph reduce in
theorem raw_two_stars_refute : solveCNF 1 (rawColourQuery negative) = some false := by
  have scope : Scoped negative := by
    intro e used
    rcases List.mem_cons.mp used with rfl | stays
    · decide
    · exact positive_scope e stays
  have simple : Loopless negative := by
    intro e used
    simp only [negative,positive,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have lives : Incident negative := by
    intro v used
    change v ∈ [0,1,2,3,4,5,6] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0,3),by decide,Or.inl rfl⟩
    · exact ⟨(1,3),by decide,Or.inl rfl⟩
    · exact ⟨(2,3),by decide,Or.inl rfl⟩
    · exact ⟨(0,3),by decide,Or.inr rfl⟩
    · exact ⟨(4,6),by decide,Or.inl rfl⟩
    · exact ⟨(5,6),by decide,Or.inl rfl⟩
    · exact ⟨(5,6),by decide,Or.inr rfl⟩
  have read : readColourGraph (paritySource (rawColourQuery negative)) = some negative := by
    rw [raw_colour_source_exact lives,read_colour_recovers scope simple]
    rfl
  exact raw_rejects_with_certificate 1 read two_stars_refute

#print axioms remove_degree_three
#print axioms two_edges_force
#print axioms proper_models_board
#print axioms representative_keeps_colour
#print axioms contract_exact
#print axioms reduce_none_unsat
#print axioms reduce_some_exact
#print axioms solve_cnf_exact
#print axioms board_poly
#print axioms closure_poly
#print axioms contract_poly
#print axioms solve_cnf_poly
#print axioms board_transfer_diff
#print axioms board_star_equal
#print axioms cascaded_pair_was_not_edge
#print axioms two_stars_refute
#print axioms positive_merges_named_vertices
#print axioms positive_strict_contraction
#print axioms raw_two_stars_refute

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn
