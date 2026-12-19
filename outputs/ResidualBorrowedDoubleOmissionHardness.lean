import ResidualBorrowedFramePathTransport
import ResidualBorrowedRecomputedOmissionHardness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Hardness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow)
open CanonicalResidual.SeedAutarky.OmissionGraph (simpleEdges)
open BudgetHardness (AutoInstance autoEncoding budgetFits rejectingSource)
open Recomputed.Hardness (replicaCount)

set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def OmitsBoth : Set AutoInstance :=
  {x | ∃ removed : List Key, removed.length ≤ x.2 ∧ AfterBoth x.1.1 x.1.2 removed}

def endpoints (r : Clause Nat) : Arc :=
  ((r.headD (positive 0)).1,(r.tail.headD (positive 0)).1)

private theorem frame_decodes (vs : List Nat) (arcs : List Arc) :
    (frame vs arcs).map endpoints = edges vs arcs := by
  unfold frame
  rw [List.map_map]
  calc
    _ = (edges vs arcs).map id := by
      apply List.map_congr_left
      intro e _
      rfl
    _ = _ := List.map_id _

def raw (x : VertexCoverInstance) : AutoInstance :=
  let old := Recomputed.Hardness.raw x
  let count := replicaCount x.graph.vertices x.k
  ((expand count (old.1.1.map endpoints),old.1.2),x.k)

private theorem frame_names {vs : List Nat} {arcs : List Arc} {e : Arc} (used : e ∈ edges vs arcs) :
    Public e.1 ∧ Public e.2 := by
  rcases List.mem_append.mp used with old | added
  · rcases mem_arcRestrictions old with ⟨i,j,_,rfl | rfl | rfl⟩ | ⟨i,_,rfl | rfl | rfl | rfl⟩ <;>
      simp only [Public,risky,quiet,mainHost,otherHost,badge] <;> omega
  · obtain ⟨i,_,b,side⟩ := extra_shape.mp added
    cases b <;> rcases side with rfl | rfl <;>
      simp only [Public,lock,banned,pivot,risky,quiet,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem mixed_names (vs : List Nat) (count : Nat) : VisibleFormula (protectedMixed vs count) := by
  intro r seen l hl
  rcases List.mem_append.mp seen with long | short
  · rcases protected_shape long with ⟨i,_,rfl⟩ | ⟨z,hz,j,_,rfl⟩
    · simp only [demand,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp only [Public,pivot,risky,quiet,positive] <;> omega
    · simp only [probe,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · change Public z
        rcases List.mem_cons.mp hz with rfl | tail
        · unfold Public
          decide
        · rcases List.mem_append.mp tail with badgeUsed | lockUsed
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp badgeUsed
            simp only [Public,badge]
            omega
          · rcases List.mem_pair.mp lockUsed with rfl | rfl <;> unfold Public <;> decide
      · unfold Public
        decide
      · simp only [Public,pad,positive]
        omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp short
    rcases List.mem_pair.mp hl with rfl | rfl <;> simp only [Public,mainHost,otherHost,positive] <;> omega

theorem raw_equivalence (x : VertexCoverInstance) (allowed : budgetFits x = true) :
    raw x ∈ OmitsBoth ↔ Recomputed.Hardness.raw x ∈ Recomputed.Hardness.RecomputedOmission := by
  let vs := x.graph.vertices
  let arcs := simpleEdges x.graph
  let count := replicaCount vs x.k
  have dedup : x.k ≤ vs.dedup.length := of_decide_eq_true allowed
  have under : x.k < count := by
    have bound := dedup.trans (List.dedup_sublist vs).length_le
    simp [count,replicaCount,Nat.min_eq_right bound]
  change (∃ removed : List Key, removed.length ≤ x.k ∧
    AfterBoth (expand count ((frame vs arcs).map endpoints)) (protectedMixed vs count) removed) ↔
    (∃ removed : List Key, removed.length ≤ x.k ∧ After (frame vs arcs) (protectedMixed vs count) removed)
  rw [frame_decodes]
  apply exists_congr
  intro removed
  apply and_congr_right
  intro spent
  exact bounded_after_exact count (edges vs arcs) (fun _ h => frame_names h) (mixed_names vs count)
    (spent.trans_lt under)

def reduction (x : VertexCoverInstance) : AutoInstance :=
  if budgetFits x = true then raw x else raw rejectingSource

theorem reduction_exact (x : VertexCoverInstance) :
    reduction x ∈ OmitsBoth ↔ x ∈ VertexCover := by
  by_cases allowed : budgetFits x = true
  · rw [reduction,ite_eq_left allowed,raw_equivalence x allowed,Recomputed.Hardness.raw_equivalence x allowed,
      BudgetHardness.automatic_source_exact]
    exact ⟨fun yes => ⟨allowed,yes⟩,And.right⟩
  · rw [reduction,ite_eq_right allowed,raw_equivalence rejectingSource (by decide),
      Recomputed.Hardness.raw_equivalence rejectingSource (by decide),BudgetHardness.automatic_source_exact]
    constructor
    · intro yes
      exact (BudgetHardness.rejecting_source_is_no
        ((BudgetHardness.automatic_source_exact rejectingSource).mpr ⟨by decide,yes⟩)).elim
    · intro yes
      exact (allowed yes.1).elim

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF

private theorem endpoints_poly : ComputableInPolyTime endpoints R E := by
  let first : ComputableInPolyTime (fun r : Clause Nat => r.headD (positive 0)) R L :=
    headD (encL := R) (positive 0)
  exact ((fst N B).comp first).prod ((fst N B).comp (first.comp (listTail L)))

private theorem binary_gate_poly {A : Type} {encoding : A ↪ List Bool} {c x i : A → Nat}
    (count : ComputableInPolyTime c encoding N) (tail : ComputableInPolyTime x encoding N)
    (index : ComputableInPolyTime i encoding N) :
    ComputableInPolyTime (fun a => gate (c a) (x a) (i a)) encoding N :=
  binary_add' (binary_mul' (const 8) (binary_add' (binary_mul' tail count) index)) (const 23)

private theorem unary_gate_poly {A : Type} {encoding : A ↪ List Bool} {c x i : A → Nat}
    (count : ComputableInPolyTime c encoding U)
    (tail : ComputableInPolyTime x encoding N) (index : ComputableInPolyTime i encoding N) :
    ComputableInPolyTime (fun a => gate (c a) (x a) (i a)) encoding N :=
  binary_gate_poly (unary_to_binary.comp count) tail index

private theorem family_poly {A : Type} (encoding : A ↪ List Bool)
    (render : Nat → A → Nat → Clause Nat)
    (renderPoly : ComputableInPolyTime (fun p : (Nat × A) × Nat => render p.1.1 p.1.2 p.2)
      (encPair (encPair U encoding) N) R) :
    ComputableInPolyTime (fun p : Nat × A => (List.range p.1).map (render p.1 p.2)) (encPair U encoding) F := by
  let emit : (Nat × A) → Nat → Clause Nat := fun p => render p.1 p.2
  have indices : ComputableInPolyTime (fun p : Nat × A => List.range p.1) (encPair U encoding) V :=
    (((map unary_to_binary).comp ComputableInPolyTime.range).comp (fst U encoding)).of_enc_eq fun _ => by simp
  exact mapWithInput (f := emit) indices renderPoly

private theorem enters_poly : ComputableInPolyTime (fun p : Nat × Nat => enterRows p.1 p.2)
    (encPair U N) F := by
  apply family_poly N enter
  let ctx := fst (encPair U N) N
  let i := snd (encPair U N) N
  exact cons' (ctx.snd'.prod (const false))
    (cons' ((unary_gate_poly ctx.fst' ctx.snd' i).prod (const true)) (const []))

private theorem exits_poly : ComputableInPolyTime (fun p : Nat × Arc => exitRows p.1 p.2)
    (encPair U E) F := by
  apply family_poly E exit
  let ctx := fst (encPair U E) N
  let i := snd (encPair U E) N
  let edge := ctx.snd'
  exact cons' ((unary_gate_poly ctx.fst' edge.fst' i).prod (const false))
    (cons' (edge.snd'.prod (const false)) (const []))

private theorem tails_poly : ComputableInPolyTime tails Es V :=
  (AutarkyProfile.dedup_poly N).comp (map (fst N N))

attribute [local irreducible] tails enterRows exitRows in
private theorem expand_poly : ComputableInPolyTime (fun p : Nat × List Arc => expand p.1 p.2) (encPair U Es) F := by
  let before : (Nat × List Arc) → Nat → CNF Nat := fun p a => enterRows p.1 a
  let after : (Nat × List Arc) → Arc → CNF Nat := fun p e => exitRows p.1 e
  have hl : ComputableInPolyTime (fun p : (Nat × List Arc) × Nat => before p.1 p.2)
      (encPair (encPair U Es) N) F :=
    enters_poly.comp ((fst (encPair U Es) N).fst'.prod (snd (encPair U Es) N))
  have hr : ComputableInPolyTime (fun p : (Nat × List Arc) × Arc => after p.1 p.2)
      (encPair (encPair U Es) E) F :=
    exits_poly.comp ((fst (encPair U Es) E).fst'.prod (snd (encPair U Es) E))
  exact listAppend' (flatMapWithInput (f := before) (tails_poly.comp (snd U Es)) hl)
    (flatMapWithInput (f := after) (snd U Es) hr)

attribute [local irreducible] Recomputed.Hardness.raw replicaCount endpoints expand in
private theorem raw_poly : ComputableInPolyTime raw encVertexCoverInstance autoEncoding := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have limit : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have inventory : ComputableInPolyTime Graph.vertices encGraph V := by fun_prop
  let vs := inventory.comp graph
  let count := Recomputed.Hardness.count_poly.comp (vs.prod limit)
  let previous := Recomputed.Hardness.raw_poly
  let frameArgs := (fst (encPair F F) N).fst'.comp previous
  let mixedArgs := (fst (encPair F F) N).snd'.comp previous
  let arcArgs := (map endpoints_poly).comp frameArgs
  exact ((expand_poly.comp (count.prod arcArgs)).prod mixedArgs).prod limit

attribute [local irreducible] budgetFits raw in
theorem reduction_poly : ComputableInPolyTime reduction encVertexCoverInstance autoEncoding :=
  BudgetHardness.budget_fits_poly.ite raw_poly (const (raw rejectingSource))

private theorem raw_promises (x : VertexCoverInstance) :
    Binary (raw x).1.1 ∧ (pinned (raw x).1.1 (positive 3) ++ (raw x).1.2).Satisfiable := by
  let vs := x.graph.vertices
  let arcs := simpleEdges x.graph
  let count := replicaCount vs x.k
  let es := edges vs arcs
  change Binary (expand count ((frame vs arcs).map endpoints)) ∧
    (pinned (expand count ((frame vs arcs).map endpoints)) (positive 3) ++ protectedMixed vs count).Satisfiable
  rw [frame_decodes]
  let a := BudgetHardness.explicitModel
  let b := extend count [] a
  have countPos : 0 < count := by simp [count,replicaCount]
  have projected : (projectedFrame count es []).eval a = true := by
    rw [budget_preserves_frame es (show ([] : List Key).length < count from countPos)]
    exact Flexible.Hardness.frame_satisfied vs arcs
  have expanded : (expand count es).eval b = true := by
    have extension := projection_complete (fun _ h => frame_names h) projected
    simpa [retained] using extension
  have onMixed (r : Clause Nat) (hr : r ∈ protectedMixed vs count) : r.eval b = true := by
    have eval := (CNF.eval_eq_true_iff ..).mp (Recomputed.Hardness.protected_satisfied vs count) r hr
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp eval
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
    change extend count [] a l.1 = l.2
    rw [extend_public (mixed_names vs count r hr l hl)]
    exact yes
  refine ⟨expanded_binary _ _,b,?_⟩
  rw [CNF.eval_append,pinned,CNF.eval_cons,Bool.and_eq_true,Bool.and_eq_true]
  have pinOn : Clause.eval b [positive 3] = true := by
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨positive 3,by simp,?_⟩
    change extend count [] a 3 = true
    rw [extend_public (x := 3) (by unfold Public; decide)]
    decide
  exact ⟨⟨pinOn,expanded⟩,(CNF.eval_eq_true_iff ..).mpr onMixed⟩

theorem reduction_promises (x : VertexCoverInstance) :
    Binary (reduction x).1.1 ∧
      (pinned (reduction x).1.1 (positive 3) ++ (reduction x).1.2).Satisfiable := by
  unfold reduction
  split
  · exact raw_promises x
  · exact raw_promises rejectingSource

theorem reduction_width_three (x : VertexCoverInstance) :
    ∀ r ∈ pinned (reduction x).1.1 (positive 3) ++ (reduction x).1.2, r.length ≤ 3 := by
  have rawWidth (y : VertexCoverInstance) :
      ∀ r ∈ pinned (raw y).1.1 (positive 3) ++ (raw y).1.2, r.length ≤ 3 := by
    intro r used
    rcases List.mem_append.mp used with frameOrPin | body
    · rcases List.mem_cons.mp frameOrPin with rfl | included
      · decide
      · exact ((raw_promises y).1 r included).trans (by decide)
    · rcases List.mem_append.mp body with long | short
      · rcases protected_shape long with ⟨i,_,rfl⟩ | ⟨z,_,j,_,rfl⟩ <;> exact Nat.le_refl 3
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp short
        exact Nat.le_succ 2
  unfold reduction
  split
  · exact rawWidth x
  · exact rawWidth rejectingSource

theorem double_omission_npHard : NPHard autoEncoding OmitsBoth :=
  VertexCover_npHard.trans ⟨reduction,reduction_poly,fun x => (reduction_exact x).symm⟩

theorem P_eq_NP_of_uniform_double_omission (answer : AutoInstance → Bool)
    (time : ComputableInPolyTime answer autoEncoding encBool)
    (correct : ∀ x, Binary x.1.1 →
      (pinned x.1.1 (positive 3) ++ x.1.2).Satisfiable → (answer x = true ↔ x ∈ OmitsBoth))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨answer ∘ reduction,time.comp reduction_poly,?_⟩
  intro x
  have promised := reduction_promises x
  exact ((correct (reduction x) promised.1 promised.2).trans (reduction_exact x)).symm


abbrev ProjectionInput := Nat × (List Arc × List Key)
abbrev projectionEncoding := encPair encNat (encPair (encList (encPair encNat encNat)) encCNF)

private def survivesAt (q : ProjectionInput) (e : Arc) (i : Nat) : Bool :=
  !q.2.2.contains (enter q.1 e.1 i) && !q.2.2.contains (exit q.1 e i)

private def boundedIntact (q : ProjectionInput) (e : Arc) : Bool :=
  (List.range (min q.2.2.length q.1)).any (survivesAt q e)

/-- Return the public binary constraints directly from the edge list and omitted keys. -/
def compressProjection (q : ProjectionInput) : CNF Nat :=
  if q.2.2.length < q.1 then q.2.1.map negativeRow
  else (q.2.1.filter (boundedIntact q)).map negativeRow

theorem compression_exact (q : ProjectionInput) :
    compressProjection q = projectedFrame q.1 q.2.1 q.2.2 := by
  by_cases under : q.2.2.length < q.1
  · rw [compressProjection,ite_eq_left under,budget_preserves_frame q.2.1 under]
  · have filters : boundedIntact q = intact q.1 q.2.2 := by
      funext e
      unfold boundedIntact intact survivesAt
      rw [Nat.min_eq_right (Nat.le_of_not_gt under)]
    rw [compressProjection,ite_eq_right under,projectedFrame,visibleEdges,filters]

theorem compression_row_bound (q : ProjectionInput) :
    (compressProjection q).length ≤ q.2.1.length := by
  rw [compression_exact,projectedFrame,List.length_map]
  exact List.length_filter_le _ _

theorem compressed_after_exact (q : ProjectionInput) {ms : CNF Nat}
    (names : ∀ e ∈ q.2.1, Public e.1 ∧ Public e.2) (scope : VisibleFormula ms) :
    AfterBoth (expand q.1 q.2.1) ms q.2.2 ↔ After (compressProjection q) ms q.2.2 := by
  rw [compression_exact]
  exact projected_after_exact q.1 q.2.1 q.2.2 names scope

private theorem survives_at_poly :
    ComputableInPolyTime (fun p : (ProjectionInput × Arc) × Nat => survivesAt p.1.1 p.1.2 p.2)
      (encPair (encPair projectionEncoding E) N) B := by
  let query := (fst (encPair projectionEncoding E) N).fst'
  let edge := (fst (encPair projectionEncoding E) N).snd'
  let index := snd (encPair projectionEncoding E) N
  let deleted := query.snd'.snd'
  let mid := binary_gate_poly query.fst' edge.fst' index
  have entrance : ComputableInPolyTime (fun p : (ProjectionInput × Arc) × Nat =>
      enter p.1.1.1 p.1.2.1 p.2) (encPair (encPair projectionEncoding E) N) R :=
    cons' (edge.fst'.prod (const false)) (cons' (mid.prod (const true)) (const []))
  have outgoing : ComputableInPolyTime (fun p : (ProjectionInput × Arc) × Nat =>
      exit p.1.1.1 p.1.2 p.2) (encPair (encPair projectionEncoding E) N) R :=
    cons' (mid.prod (const false)) (cons' (edge.snd'.prod (const false)) (const []))
  exact bool_and' (bool_not.comp (contains deleted entrance)) (bool_not.comp (contains deleted outgoing))

attribute [local irreducible] survivesAt in
private theorem bounded_intact_poly :
    ComputableInPolyTime (fun p : ProjectionInput × Arc => boundedIntact p.1 p.2)
      (encPair projectionEncoding E) B := by
  let query := fst projectionEncoding E
  let removedLength := (length_list R).comp query.snd'.snd'
  let limit := binary_min_unary' removedLength query.fst'
  have indices : ComputableInPolyTime
      (fun p : ProjectionInput × Arc => List.range (min p.1.2.2.length p.1.1))
      (encPair projectionEncoding E) V :=
    (((map unary_to_binary).comp ComputableInPolyTime.range).comp limit).of_enc_eq fun _ => by simp
  let check : (ProjectionInput × Arc) → Nat → Bool := fun p i => survivesAt p.1 p.2 i
  exact anyWithInput (test := check) indices survives_at_poly

attribute [local irreducible] boundedIntact negativeRow in
theorem compression_poly : ComputableInPolyTime compressProjection projectionEncoding F := by
  let count := fst N (encPair Es F)
  let es := (snd N (encPair Es F)).fst'
  let removed := (snd N (encPair Es F)).snd'
  let removedLength := unary_to_binary.comp ((length_list R).comp removed)
  let shortcut := binary_lt' removedLength count
  let eligible := filterWithInput (test := boundedIntact) es bounded_intact_poly
  let render : ComputableInPolyTime (List.map negativeRow) Es F := map BudgetHardness.negative_row_poly
  exact (shortcut.ite (render.comp es) (render.comp eligible)).of_enc_eq fun q => by
    by_cases under : q.2.2.length < q.1 <;> simp [compressProjection,under]

theorem public_projection_poly :
    ComputableInPolyTime (fun q : ProjectionInput => projectedFrame q.1 q.2.1 q.2.2)
      projectionEncoding F :=
  compression_poly.of_enc_eq fun q => congrArg F (compression_exact q).symm

#print axioms raw_equivalence
#print axioms reduction_exact
#print axioms reduction_poly
#print axioms reduction_promises
#print axioms reduction_width_three
#print axioms double_omission_npHard
#print axioms P_eq_NP_of_uniform_double_omission
#print axioms compression_exact
#print axioms compression_row_bound
#print axioms compressed_after_exact
#print axioms compression_poly
#print axioms public_projection_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Hardness
