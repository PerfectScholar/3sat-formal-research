import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionConflictKernelRealization
import ResidualBinaryOmissionGraphHardness
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.BudgetHardness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow)
open CanonicalResidual.SeedAutarky.OmissionGraph (simpleEdges)

set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

abbrev Instance := (CNF Nat × CNF Nat) × (List Plan × Nat)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev M := encPair L L
private abbrev Q := encPair (encPair R L) (encPair M M)
private abbrev Qs := encList Q

abbrev encoding := encPair (encPair F F) (encPair Qs N)

def reduce (x : VertexCoverInstance) : Instance :=
  ((base x.graph.vertices (simpleEdges x.graph),mixed x.graph.vertices),
    (recipeList x.graph.vertices,x.k))

def accepts (x : Instance) : Prop :=
  x.2.2 ≤ (x.2.1.map target).dedup.length ∧
    ∃ picked : List Key, picked.length ≤ x.2.2 ∧
      ready (GuardImplicationTable.build x.1.1,positive 3) (survivorsOf x.2.1 picked) = true

def BoundedOmission : Set Instance := { x | accepts x }

theorem simple_arcs_loopless (g : Graph) : loopless (simpleEdges g) :=
  fun _ used => bne_iff_ne.mp (List.mem_filter.mp used).2

private theorem demand_injective : Function.Injective demand := by
  intro i j same
  have name : pivot i = pivot j := congrArg (fun r => (r.headD (positive 0)).1) same
  unfold pivot at name
  omega

private def demandEmbedding : Nat ↪ Key := ⟨demand,demand_injective⟩

private theorem target_count (vs : List Nat) :
    ((recipeList vs).map target).dedup.length = vs.toFinset.card := by
  have shape : (recipeList vs).map target = vs.map demand := by
    simp only [recipeList,List.map_map]
    rfl
  rw [shape,← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have equal : (vs.map demand).dedup.toFinset = vs.toFinset.map demandEmbedding := by
    ext r
    simp only [List.mem_toFinset,List.mem_dedup,List.mem_map,Finset.mem_map,demandEmbedding,
      Function.Embedding.coeFn_mk]
  rw [equal,Finset.card_map]

private theorem joined_of_adj {g : Graph} {i j : Nat} (hi : i ∈ g.vertices) (hj : j ∈ g.vertices)
    (edge : g.toSimpleGraph.Adj i j) : joined (simpleEdges g) i j := by
  obtain ⟨different,ij | ji⟩ := Graph.toSimpleGraph_adj.mp edge
  · exact Or.inl (List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨ij,hi,hj⟩,bne_iff_ne.mpr different⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨ji,hj,hi⟩,bne_iff_ne.mpr different.symm⟩)

private theorem adj_of_joined {g : Graph} {i j : Nat} (edge : joined (simpleEdges g) i j) :
    g.toSimpleGraph.Adj i j := by
  rcases edge with ij | ji
  · obtain ⟨present,ne⟩ := List.mem_filter.mp ij
    exact Graph.toSimpleGraph_adj.mpr ⟨bne_iff_ne.mp ne,Or.inl (VertexCover.mem_declaredEdges.mp present).1⟩
  · obtain ⟨present,ne⟩ := List.mem_filter.mp ji
    exact Graph.toSimpleGraph_adj.mpr ⟨(bne_iff_ne.mp ne).symm,Or.inr (VertexCover.mem_declaredEdges.mp present).1⟩

theorem reduction_exact (x : VertexCoverInstance) : reduce x ∈ BoundedOmission ↔ x ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le]
  change (x.k ≤ ((recipeList x.graph.vertices).map target).dedup.length ∧
    ∃ picked : List Key, picked.length ≤ x.k ∧
      ready (oracle x.graph.vertices (simpleEdges x.graph)) (survivorsOf (recipeList x.graph.vertices) picked) = true) ↔ _
  rw [target_count]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨picked,limit,readyPlans⟩
    let cover := (x.graph.vertices.filter fun v => picked.contains (demand v)).toFinset
    have member (v : Nat) : v ∈ cover ↔ v ∈ x.graph.vertices ∧ demand v ∈ picked := by
      simp [cover]
    have subset : cover.map demandEmbedding ⊆ picked.toFinset := by
      intro r hr
      obtain ⟨v,used,rfl⟩ := Finset.mem_map.mp hr
      exact List.mem_toFinset.mpr ((member v).mp used).2
    have count := (Finset.card_le_card subset).trans (List.toFinset_card_le picked)
    rw [Finset.card_map] at count
    refine ⟨cover,fun v used => ((member v).mp used).1,?_,count.trans limit⟩
    intro i hi j hj edge
    by_contra! both
    have absentI : demand i ∉ picked := fun used => both.1 ((member i).mpr ⟨hi,used⟩)
    have absentJ : demand j ∉ picked := fun used => both.2 ((member j).mpr ⟨hj,used⟩)
    have first : recipe i ∈ survivorsOf (recipeList x.graph.vertices) picked := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map_of_mem hi,by change (!picked.contains (demand i)) = true; simp [absentI]⟩
    have last : recipe j ∈ survivorsOf (recipeList x.graph.vertices) picked := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map_of_mem hj,by change (!picked.contains (demand j)) = true; simp [absentJ]⟩
    have compatible := (ready_exact ..).mp readyPlans _ first _ last
    exact (prescribed_pair_exact (simple_arcs_loopless x.graph) i j).mp compatible (joined_of_adj hi hj edge)
  · rintro ⟨cover,_,hits,bound⟩
    let picked := cover.toList.map demand
    have size : picked.length ≤ x.k := by simpa [picked] using bound
    refine ⟨picked,size,(ready_exact ..).mpr ?_⟩
    intro q hq r hr
    obtain ⟨qList,qKeep⟩ := List.mem_filter.mp hq
    obtain ⟨rList,rKeep⟩ := List.mem_filter.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp qList
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rList
    apply (prescribed_pair_exact (simple_arcs_loopless x.graph) i j).mpr
    intro joinedEdge
    rcases hits _ hi _ hj (adj_of_joined joinedEdge) with left | right
    · have used : demand i ∈ picked := List.mem_map_of_mem (Finset.mem_toList.mpr left)
      change (!picked.contains (demand i)) = true at qKeep
      simp [used] at qKeep
    · have used : demand j ∈ picked := List.mem_map_of_mem (Finset.mem_toList.mpr right)
      change (!picked.contains (demand j)) = true at rKeep
      simp [used] at rKeep

theorem reduction_selects_exactly (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ x.k ≤ x.graph.vertices.toFinset.card ∧
      ∃ qs, select x.k (oracle x.graph.vertices (simpleEdges x.graph)) (recipeList x.graph.vertices) = some qs := by
  rw [← reduction_exact,select_exact]
  change (x.k ≤ ((recipeList x.graph.vertices).map target).dedup.length ∧ _) ↔ _
  rw [target_count]
  rfl

theorem reduction_uses_valid_recipes (x : VertexCoverInstance) :
    Binary (reduce x).1.1 ∧ ∀ q ∈ (reduce x).2.1,
      Valid (Borrowed.prepare (pinned (reduce x).1.1 (positive 3)) (reduce x).1.2) q :=
  ⟨binary_base x.graph.vertices (simpleEdges x.graph),recipe_list_valid (simple_arcs_loopless x.graph)⟩

def explicitModel (v : Nat) : Bool :=
  decide (v = 3 ∨ v = 6 ∨ (8 ≤ v ∧ (v % 8 = 2 ∨ v % 8 = 4)))

private theorem risky_is_off (v : Nat) : explicitModel (risky v) = false := by
  simp [explicitModel,risky]

private theorem head_is_off (v : Nat) : explicitModel (mainHost v) = false := by
  simp [explicitModel,mainHost]

private theorem quiet_is_on (v : Nat) : explicitModel (quiet v) = true := by
  simp [explicitModel,quiet]

private theorem tail_is_on (v : Nat) : explicitModel (otherHost v) = true := by
  simp [explicitModel,otherHost]

theorem negative_satisfied (e : Arc) (off : explicitModel e.1 = false ∨ explicitModel e.2 = false) :
    (negativeRow e).eval explicitModel = true := by
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases off with first | second
  · exact ⟨(e.1,false),by simp [negativeRow],first⟩
  · exact ⟨(e.2,false),by simp [negativeRow],second⟩

theorem base_satisfied (vs : List Nat) (arcs : List Arc) : (base vs arcs).eval explicitModel = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r read
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp read
  apply negative_satisfied
  rcases List.mem_append.mp seen with i | j
  · obtain ⟨⟨l,r⟩,_,cases⟩ := List.mem_flatMap.mp i
    simp only [edgeRestrictions,List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with rfl | rfl | rfl
    · exact Or.inl (risky_is_off l)
    · exact Or.inl (head_is_off l)
    · exact Or.inl (head_is_off r)
  · obtain ⟨v,_,cases⟩ := List.mem_flatMap.mp j
    simp only [vertexRestrictions,List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with rfl | rfl | rfl | rfl
    · exact Or.inr (show explicitModel 5 = false from by decide)
    · exact Or.inr (show explicitModel 5 = false from by decide)
    · exact Or.inl (risky_is_off v)
    · exact Or.inl (head_is_off v)

theorem mixed_satisfied (vs : List Nat) : (mixed vs).eval explicitModel = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r seen
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases List.mem_append.mp seen with wide | short
  · rcases List.mem_append.mp wide with original | guards
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp original
      exact ⟨positive (quiet v),by simp [demand],quiet_is_on v⟩
    · rcases List.mem_cons.mp guards with rfl | rest
      · exact ⟨positive 6,by simp [guardRow],show explicitModel 6 = true from by decide⟩
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp rest
        exact ⟨positive 6,by simp [guardRow],show explicitModel 6 = true from by decide⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp short
    exact ⟨positive (otherHost v),by simp [hostRow],tail_is_on v⟩

theorem reduction_input_is_satisfiable (x : VertexCoverInstance) :
    (pinned (reduce x).1.1 (positive 3) ++ (reduce x).1.2).Satisfiable := by
  refine ⟨explicitModel,?_⟩
  change (pinned (base x.graph.vertices (simpleEdges x.graph)) (positive 3) ++ mixed x.graph.vertices).eval
    explicitModel = true
  rw [CNF.eval_append,pinned,CNF.eval_cons,base_satisfied,mixed_satisfied]
  decide

attribute [local irreducible] ComputableInPolyTime

theorem label_poly (c : Nat) :
    ComputableInPolyTime (fun v : Nat => 8*v+c) N N :=
  binary_add' (binary_mul' (const (encOut := N) 8) id') (const (encOut := N) c)

private theorem literal_poly (c : Nat) : ComputableInPolyTime (fun v : Nat => positive (8*v+c)) N L :=
  (label_poly c).prod (const (encOut := B) true)

theorem demand_poly : ComputableInPolyTime demand N R :=
  cons' (literal_poly 8) (cons' (literal_poly 9) (cons' (literal_poly 10) (const [])))

theorem host_poly : ComputableInPolyTime hostRow N R :=
  cons' (literal_poly 11) (cons' (literal_poly 12) (const []))

theorem guard_poly : ComputableInPolyTime guardRow N R :=
  cons' (id'.prod (const (encOut := B) true))
    (cons' (const (positive 6)) (cons' (const (positive 7)) (const [])))

private theorem edge_restrictions_poly : ComputableInPolyTime edgeRestrictions E Es := by
  let x := fst N N
  let y := snd N N
  let badX := (label_poly 9).comp x
  let badY := (label_poly 9).comp y
  let headX := (label_poly 11).comp x
  let headY := (label_poly 11).comp y
  exact cons' (badX.prod badY) (cons' (headX.prod badY) (cons' (headY.prod badX) (const [])))

private theorem vertex_restrictions_poly : ComputableInPolyTime vertexRestrictions N Es := by
  let badge := label_poly 13
  let five := const (encIn := N) (encOut := N) 5
  exact cons' ((label_poly 10).prod five) (cons' ((label_poly 12).prod five)
    (cons' ((label_poly 9).prod badge) (cons' ((label_poly 11).prod badge) (const []))))

theorem negative_row_poly : ComputableInPolyTime negativeRow E R :=
  cons' ((fst N N).prod (const (encOut := B) false))
    (cons' ((snd N N).prod (const (encOut := B) false)) (const []))

attribute [local irreducible] negativeRow edgeRestrictions vertexRestrictions in
theorem base_poly :
    ComputableInPolyTime (fun p : List Nat × List Arc => base p.1 p.2) (encPair V Es) F := by
  let arcs := flatMapWithInput (f := fun (_ : List Nat × List Arc) (e : Arc) => edgeRestrictions e)
    (snd V Es) (edge_restrictions_poly.comp (snd (encPair V Es) E))
  let vertices := flatMapWithInput (f := fun (_ : List Nat × List Arc) (v : Nat) => vertexRestrictions v)
    (fst V Es) (vertex_restrictions_poly.comp (snd (encPair V Es) N))
  exact (map negative_row_poly).comp (listAppend' arcs vertices)

attribute [local irreducible] demand guardRow hostRow in
private theorem mixed_poly : ComputableInPolyTime mixed V F := by
  let tags := map (guard_poly.comp (label_poly 13))
  let guards := cons' (const (guardRow 5)) tags
  exact listAppend' (listAppend' (map demand_poly) guards) (map host_poly)

attribute [local irreducible] demand in
private theorem recipe_poly : ComputableInPolyTime recipe N Q :=
  (demand_poly.prod (literal_poly 8)).prod
    (((literal_poly 11).prod (literal_poly 9)).prod ((literal_poly 12).prod (literal_poly 10)))

theorem simple_edges_poly : ComputableInPolyTime simpleEdges encGraph Es := by
  have apart : ComputableInPolyTime (fun e : Arc => e.1 != e.2) E B :=
    bool_not.comp (beq (fst N N) (snd N N))
  exact (filter apart).comp VertexCover.computableInPolyTime_declaredEdges

attribute [local irreducible] base mixed recipeList simpleEdges in
theorem reduction_poly : ComputableInPolyTime reduce encVertexCoverInstance encoding := by
  have source : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have limit : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have inventory : ComputableInPolyTime Graph.vertices encGraph V := by fun_prop
  have plans : ComputableInPolyTime recipeList V Qs := by
    exact (map recipe_poly).of_enc_eq fun _ => by unfold recipeList; rfl
  let vs := inventory.comp source
  let es := simple_edges_poly.comp source
  exact ((base_poly.comp (vs.prod es)).prod (mixed_poly.comp vs)).prod ((plans.comp vs).prod limit)

theorem unrestricted_omission_npHard : NPHard encoding BoundedOmission :=
  VertexCover_npHard.trans ⟨reduce,reduction_poly,fun x => (reduction_exact x).symm⟩

theorem P_eq_NP_of_uniform_legal_omission (answer : Instance → Bool)
    (time : ComputableInPolyTime answer encoding encBool)
    (correct : ∀ x,
      Binary x.1.1 →
      (pinned x.1.1 (positive 3) ++ x.1.2).Satisfiable →
      (∀ q ∈ x.2.1, Valid (Borrowed.prepare (pinned x.1.1 (positive 3)) x.1.2) q) →
      (answer x = true ↔ x ∈ BoundedOmission)) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨answer ∘ reduce,time.comp reduction_poly,?_⟩
  intro x
  have laws := reduction_uses_valid_recipes x
  exact ((correct (reduce x) laws.1 (reduction_input_is_satisfiable x) laws.2).trans (reduction_exact x)).symm

#print axioms reduction_exact
#print axioms reduction_selects_exactly
#print axioms reduction_uses_valid_recipes
#print axioms reduction_input_is_satisfiable
#print axioms reduction_poly
#print axioms unrestricted_omission_npHard
#print axioms P_eq_NP_of_uniform_legal_omission


abbrev AutoInstance := (CNF Nat × CNF Nat) × Nat

abbrev autoEncoding := encPair (encPair F F) N

def AutomaticOmission : Set AutoInstance :=
  {x | let o := (GuardImplicationTable.build x.1.1,positive 3)
    ∃ picked : List Key, picked.length ≤ x.2 ∧
      ready o (survivorsOf (Cached.plans (Cached.prepare o x.1.2)) picked) = true}

def autoBaseReduce (x : VertexCoverInstance) : AutoInstance := ((reduce x).1,x.k)

def budgetFits (x : VertexCoverInstance) : Bool := decide (x.k ≤ x.graph.vertices.dedup.length)

private theorem budget_fits_exact (x : VertexCoverInstance) :
    budgetFits x = true ↔ x.k ≤ x.graph.vertices.toFinset.card := by
  have equal : x.graph.vertices.dedup.toFinset = x.graph.vertices.toFinset := by
    ext v
    simp
  have count := List.toFinset_card_of_nodup (List.nodup_dedup x.graph.vertices)
  rw [equal] at count
  simp [budgetFits,← count]

theorem automatic_source_exact (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ budgetFits x = true ∧ autoBaseReduce x ∈ AutomaticOmission := by
  rw [← reduction_exact,budget_fits_exact]
  change (x.k ≤ ((recipeList x.graph.vertices).map target).dedup.length ∧
    ∃ removed : List Key, removed.length ≤ x.k ∧ ready (oracle x.graph.vertices (simpleEdges x.graph))
      (survivorsOf (recipeList x.graph.vertices) removed) = true) ↔
    x.k ≤ x.graph.vertices.toFinset.card ∧ ∃ removed : List Key, removed.length ≤ x.k ∧
      ready (oracle x.graph.vertices (simpleEdges x.graph))
        (survivorsOf (actualPlans x.graph.vertices (simpleEdges x.graph)) removed) = true
  rw [target_count]
  apply and_congr_right
  intro _
  apply exists_congr
  intro rm
  exact and_congr_right (fun _ => (automatic_omission_exact (simple_arcs_loopless x.graph) rm).symm)

def rejectingSource : VertexCoverInstance := ⟨⟨[0,1],[(0,1)]⟩,0⟩

theorem rejecting_source_is_no : rejectingSource ∉ VertexCover := by
  intro yes
  obtain ⟨S,_,covers,len⟩ := mem_VertexCover_iff.mp yes
  have empty : S = ∅ := Finset.card_eq_zero.mp len
  subst S
  have edge : rejectingSource.graph.toSimpleGraph.Adj 0 1 :=
    Graph.toSimpleGraph_adj.mpr ⟨by decide,Or.inl (by simp [rejectingSource])⟩
  have covered := covers 0 (by simp [rejectingSource]) 1 (by simp [rejectingSource]) edge
  simp at covered

def autoReduce (x : VertexCoverInstance) : AutoInstance :=
  if budgetFits x then autoBaseReduce x else autoBaseReduce rejectingSource

theorem automatic_reduction_exact (x : VertexCoverInstance) :
    autoReduce x ∈ AutomaticOmission ↔ x ∈ VertexCover := by
  by_cases h : budgetFits x = true
  · simp only [autoReduce,h,ite_true,automatic_source_exact,true_and]
  · have reject : autoBaseReduce rejectingSource ∉ AutomaticOmission :=
      fun yes => rejecting_source_is_no ((automatic_source_exact _).mpr ⟨by decide,yes⟩)
    rw [autoReduce,ite_eq_right h,automatic_source_exact]
    exact iff_of_false reject (fun both => h both.1)

theorem budget_fits_poly : ComputableInPolyTime budgetFits encVertexCoverInstance B := by
  have source : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have limit : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have inventory : ComputableInPolyTime Graph.vertices encGraph V := by fun_prop
  let size := unary_to_binary.comp (((length_list N).comp (AutarkyProfile.dedup_poly N)).comp (inventory.comp source))
  exact binary_le' limit size

attribute [local irreducible] reduce in
private theorem auto_base_reduce_poly : ComputableInPolyTime autoBaseReduce encVertexCoverInstance autoEncoding :=
  (((fst (encPair F F) (encPair Qs N)).prod (snd (encPair F F) (encPair Qs N)).snd').comp reduction_poly).of_enc_eq
    (fun x => by simp [autoBaseReduce,reduce])

attribute [local irreducible] budgetFits autoBaseReduce in
theorem automatic_reduction_poly : ComputableInPolyTime autoReduce encVertexCoverInstance autoEncoding :=
  budget_fits_poly.ite auto_base_reduce_poly (const (autoBaseReduce rejectingSource))

theorem automatic_omission_npHard : NPHard autoEncoding AutomaticOmission :=
  VertexCover_npHard.trans ⟨autoReduce,automatic_reduction_poly,fun x => (automatic_reduction_exact x).symm⟩

theorem automatic_reduction_promises (x : VertexCoverInstance) :
    Binary (autoReduce x).1.1 ∧
      (pinned (autoReduce x).1.1 (positive 3) ++ (autoReduce x).1.2).Satisfiable := by
  have made (y : VertexCoverInstance) :
      Binary (autoBaseReduce y).1.1 ∧
      (pinned (autoBaseReduce y).1.1 (positive 3) ++ (autoBaseReduce y).1.2).Satisfiable :=
    ⟨(reduction_uses_valid_recipes y).1,reduction_input_is_satisfiable y⟩
  unfold autoReduce
  by_cases h : budgetFits x = true
  · rw [ite_eq_left h]
    exact made x
  · rw [ite_eq_right h]
    exact made rejectingSource

theorem P_eq_NP_of_uniform_automatic_omission (answer : AutoInstance → Bool)
    (time : ComputableInPolyTime answer autoEncoding encBool)
    (correct : ∀ x, Binary x.1.1 →
      (pinned x.1.1 (positive 3) ++ x.1.2).Satisfiable → (answer x = true ↔ x ∈ AutomaticOmission))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨answer ∘ autoReduce,time.comp automatic_reduction_poly,?_⟩
  intro x
  have promised := automatic_reduction_promises x
  exact ((correct (autoReduce x) promised.1 promised.2).trans (automatic_reduction_exact x)).symm

#print axioms automatic_source_exact
#print axioms automatic_reduction_exact
#print axioms automatic_reduction_poly
#print axioms automatic_omission_npHard
#print axioms automatic_reduction_promises
#print axioms P_eq_NP_of_uniform_automatic_omission


private abbrev O := encPinOracle
private abbrev Pos := encPair O (encPair F F)
private abbrev Keys := encList R

private def autoOracle (x : AutoInstance) : PinOracle := (GuardImplicationTable.build x.1.1,positive 3)
private def autoSeed (x : AutoInstance) : List Plan := Cached.plans (Cached.prepare (autoOracle x) x.1.2)
private def autoInventory (x : AutoInstance) : List Key := (autoSeed x).map target

private def verifyAutomatic (u : AutoInstance × List Key) : Bool :=
  decide (u.2.length ≤ u.1.2) && ready (autoOracle u.1) (survivorsOf (autoSeed u.1) u.2)

private theorem auto_oracle_poly : ComputableInPolyTime autoOracle autoEncoding O :=
  (GuardImplicationTable.build_poly.comp (fst (encPair F F) N).fst').prod (const (positive 3))

attribute [local irreducible] autoOracle Cached.prepare Cached.plans in
private theorem auto_seed_poly : ComputableInPolyTime autoSeed autoEncoding Qs :=
  Cached.plans_poly.comp (Cached.prepare_poly.comp (auto_oracle_poly.prod (fst (encPair F F) N).snd'))

attribute [local irreducible] autoSeed in
private theorem auto_inventory_poly : ComputableInPolyTime autoInventory autoEncoding Keys :=
  (map (fst (encPair R L) (encPair M M)).fst').comp auto_seed_poly

private theorem survivor_poly :
    ComputableInPolyTime (fun p : List Plan × List Key => survivorsOf p.1 p.2) (encPair Qs Keys) Qs := by
  let p := fst (encPair Qs Keys) Q
  let q := snd (encPair Qs Keys) Q
  let t := ((fst (encPair R L) (encPair M M)).fst').comp q
  exact filterWithInput (test := fun (p : List Plan × List Key) q => !p.2.contains (target q))
    (fst Qs Keys) (bool_not.comp (contains p.snd' t))

attribute [local irreducible] autoOracle autoSeed survivorsOf ready in
private theorem verify_automatic_poly :
    ComputableInPolyTime verifyAutomatic (encWithEntries autoEncoding R) encBool := by
  let a := fst autoEncoding Keys
  let ks := snd autoEncoding Keys
  let sizes := unary_to_binary.comp ((length_list R).comp ks)
  let count := binary_le' sizes a.snd'
  let remain := survivor_poly.comp ((auto_seed_poly.comp a).prod ks)
  let good := OneOmission.ready_poly.comp ((auto_oracle_poly.comp a).prod remain)
  exact bool_and' count good

private theorem survivor_keys_toFinset (ps : List Plan) (keys : List Key) :
    survivorsOf ps keys.toFinset.toList = survivorsOf ps keys := by
  unfold survivorsOf
  apply List.filter_congr
  intro q _
  have same : keys.toFinset.toList.contains (target q) = keys.contains (target q) :=
    Bool.eq_iff_iff.mpr (by simp)
  rw [same]

theorem automatic_omission_in_NP : AutomaticOmission ∈ NP autoEncoding := by
  have tested := mem_NP_of_subsetWitness
    (P := fun x s => s.card ≤ x.2 ∧ ready (autoOracle x) (survivorsOf (autoSeed x) s.toList) = true)
    auto_inventory_poly verify_automatic_poly (fun x ls unique _ => by
      simp only [verifyAutomatic,Bool.and_eq_true,decide_eq_true_eq,List.toFinset_card_of_nodup unique,
        survivor_keys_toFinset])
  convert tested using 1
  ext x
  constructor
  · rintro ⟨keys,bound,works⟩
    let kept := keys.toFinset.filter (· ∈ autoInventory x)
    have count : kept.card ≤ keys.length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le keys)
    have same : survivorsOf (autoSeed x) kept.toList = survivorsOf (autoSeed x) keys := by
      unfold survivorsOf
      apply List.filter_congr
      intro q hq
      have inside : target q ∈ autoInventory x := List.mem_map_of_mem hq
      have readsSame : kept.toList.contains (target q) = keys.contains (target q) :=
        Bool.eq_iff_iff.mpr (by simp [kept,inside])
      rw [readsSame]
    refine ⟨kept,fun _ h => (Finset.mem_filter.mp h).2,count.trans bound,?_⟩
    rw [same]
    exact works
  · rintro ⟨chosen,_,bound,works⟩
    exact ⟨chosen.toList,by simpa using bound,works⟩

theorem automatic_omission_npComplete : NPComplete autoEncoding AutomaticOmission :=
  ⟨automatic_omission_in_NP,automatic_omission_npHard⟩

#print axioms automatic_omission_in_NP
#print axioms automatic_omission_npComplete


private theorem mixed_width (vs : List Nat) (r : Clause Nat) (used : r ∈ mixed vs) : r.length ≤ 3 := by
  rcases List.mem_append.mp used with long | short
  · rcases List.mem_append.mp long with main | fillers
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp main
      change 3 ≤ 3
      decide
    · rcases List.mem_cons.mp fillers with rfl | other
      · change 3 ≤ 3
        decide
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp other
        change 3 ≤ 3
        decide
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp short
    change 2 ≤ 3
    decide

theorem automatic_reduction_is_width_three (x : VertexCoverInstance) :
    ∀ r ∈ pinned (autoReduce x).1.1 (positive 3) ++ (autoReduce x).1.2, r.length ≤ 3 := by
  have source (y : VertexCoverInstance) :
      ∀ r ∈ pinned (autoBaseReduce y).1.1 (positive 3) ++ (autoBaseReduce y).1.2, r.length ≤ 3 := by
    intro r used
    rcases List.mem_append.mp used with bounded | extra
    · rcases List.mem_cons.mp bounded with rfl | old
      · change 1 ≤ 3
        decide
      · exact ((reduction_uses_valid_recipes y).1 _ old).trans (by decide)
    · exact mixed_width _ _ extra
  unfold autoReduce
  by_cases h : budgetFits x = true
  · rw [ite_eq_left h]
    exact source x
  · rw [ite_eq_right h]
    exact source rejectingSource

#print axioms automatic_reduction_is_width_three

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.BudgetHardness
