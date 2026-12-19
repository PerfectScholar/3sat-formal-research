import ResidualProbeSharedSeedPairFixedPointStability

/-! A binary polynomial-time reduction to the checked exact-rule fixed points. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function

abbrev Query := Edges × Nat
abbrev encQuery := encPair (encList (encPair encNat encNat)) encNat

def within (q : Query) : Prop := ∃ s : Finset Nat,edgeCover q.1 s ∧ s.card ≤ q.2

def FixedCover : Set Query := {q | simplify q.1 = none ∧ within q}

def clean (G : Graph) : Edges := (VertexCover.declaredEdges G).filter (fun e => e.1 != e.2)

theorem clean_loopless (G : Graph) : Loopless (clean G) := by
  intro v hv
  simpa [clean] using (List.mem_filter.mp hv).2

private theorem clean_adj {G : Graph} {u v : Nat} :
    (u,v) ∈ clean G ↔ (u,v) ∈ G.edges ∧ u ∈ G.vertices ∧ v ∈ G.vertices ∧ u ≠ v := by
  simp only [clean,List.mem_filter,VertexCover.mem_declaredEdges,bne_iff_ne,ne_eq]
  tauto

theorem source_exact (q : VertexCoverInstance) :
    q ∈ VertexCover ↔ q.k ≤ q.graph.vertices.toFinset.card ∧ within (clean q.graph,q.k) := by
  rw [mem_VertexCover_iff_exists_card_le]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,_,cover,cap⟩
    refine ⟨t,?_,cap⟩
    rintro ⟨u,v⟩ he
    obtain ⟨edge,hu,hv,apart⟩ := clean_adj.mp he
    exact cover u hu v hv (Graph.toSimpleGraph_adj.mpr ⟨apart,.inl edge⟩)
  · rintro ⟨t,cover,cap⟩
    let inside := t ∩ q.graph.vertices.toFinset
    refine ⟨inside,fun _ hv => List.mem_toFinset.mp (Finset.mem_inter.mp hv).2,?_,
      (Finset.card_le_card Finset.inter_subset_left).trans cap⟩
    intro u hu v hv adj
    obtain ⟨apart,uv | vu⟩ := Graph.toSimpleGraph_adj.mp adj
    · exact (cover _ (clean_adj.mpr ⟨uv,hu,hv,apart⟩)).imp
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr hu⟩)
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr hv⟩)
    · exact (cover _ (clean_adj.mpr ⟨vu,hv,hu,apart.symm⟩)).symm.imp
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr hu⟩)
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr hv⟩)

def shifted (q : Query) : Query :=
  (pad q.1,4*(vertices q.1).toFinset.card+q.2)

def negative : Query := (pad [(0,1)],0)

theorem negative_rejects : ¬within negative := by
  rintro ⟨s,cover,cap⟩
  have empty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero cap)
  have edge : rootEdge (0,1) ∈ negative.1 := root_edge (by simp)
  have used := cover _ edge
  simp [empty] at used

def reduce (q : VertexCoverInstance) : Query :=
  if q.k ≤ q.graph.vertices.toFinset.card then shifted (clean q.graph,q.k) else negative

theorem reduce_fixed (q : VertexCoverInstance) : simplify (reduce q).1 = none := by
  unfold reduce
  split
  · exact pad_fixed (clean_loopless _)
  · apply pad_fixed
    intro v h
    have coordinates : (v,v) = (0,1) := List.mem_singleton.mp h
    have a := congrArg Prod.fst coordinates
    have b := congrArg Prod.snd coordinates
    omega

theorem reduce_correct (q : VertexCoverInstance) : within (reduce q) ↔ q ∈ VertexCover := by
  rw [source_exact]
  unfold reduce
  split
  · rename_i cap
    rw [and_iff_right cap]
    exact budget_iff _ _
  · rename_i invalid
    exact iff_of_false negative_rejects (fun h => invalid h.1)

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N

set_option maxHeartbeats 1600000

private theorem root_poly : ComputableInPolyTime root N N := by
  have times := binary_mul' (const (encIn := N) 8) id'
  exact times.of_enc_eq (fun v => by simp [root,tag])

private def offsets : Edges := localEdges.map (fun e => (e.1.val,e.2.val))

theorem frame_poly : ComputableInPolyTime frame N Es := by
  let base := root_poly.comp (fst N E)
  let shift := snd N E
  have relabel : ComputableInPolyTime (fun p : Nat × (Nat × Nat) =>
      (root p.1+p.2.1,root p.1+p.2.2)) (encPair N E) E :=
    (binary_add' base shift.fst').prod (binary_add' base shift.snd')
  have loop := mapWithInput (f := fun v (e : Nat × Nat) => (root v+e.1,root v+e.2))
    (const (encIn := N) offsets) relabel
  exact loop.of_enc_eq (fun v => by simp [offsets,frame,root,tag,List.map_map,Function.comp_apply])

theorem pad_poly : ComputableInPolyTime pad Es Es := by
  have between : ComputableInPolyTime rootEdge E E :=
    (root_poly.comp (fst N N)).prod (root_poly.comp (snd N N))
  have added := flatMapWithInput (f := fun (_ : Edges) v => frame v) vertices_poly
    (frame_poly.comp (snd Es N))
  exact (listAppend E).comp ((map between).prod added)

theorem clean_poly : ComputableInPolyTime clean encGraph Es := by
  let different := ComputableInPolyTime.bne (fst N N) (snd N N)
  exact (filter different).comp VertexCover.computableInPolyTime_declaredEdges

private theorem vertex_count_as_length (g : Edges) :
    (vertices g).toFinset.card = (vertices g).length :=
  List.toFinset_card_of_nodup (List.nodup_dedup _)

theorem shifted_poly : ComputableInPolyTime shifted encQuery encQuery := by
  let graph := fst Es N
  let size := unary_to_binary.comp ((length_list N).comp (vertices_poly.comp graph))
  let overhead := binary_mul' (const (encIn := encQuery) 4) size
  let budget := binary_add' overhead (snd Es N)
  exact ((pad_poly.comp graph).prod budget).of_enc_eq
    (fun q => by simp [shifted,vertex_count_as_length])

theorem reduce_poly : ComputableInPolyTime reduce encVertexCoverInstance encQuery := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have k : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have names : ComputableInPolyTime Graph.vertices encGraph Ns := by fun_prop
  let dedup := (AutarkyProfile.dedup_poly N).comp (names.comp graph)
  let size := unary_to_binary.comp ((length_list N).comp dedup)
  let cap := binary_le' k size
  let image := shifted_poly.comp ((clean_poly.comp graph).prod k)
  exact (cap.ite image (const negative)).of_enc_eq (fun q => by
    have count : q.graph.vertices.dedup.length = q.graph.vertices.toFinset.card := by
      rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)]
    simp only [reduce,count,Function.comp_apply,decide_eq_true_eq])

theorem vertex_cover_to_fixed : PolyTimeReducible encVertexCoverInstance encQuery VertexCover FixedCover :=
  ⟨reduce,reduce_poly,fun q => by
    change q ∈ VertexCover ↔ simplify (reduce q).1 = none ∧ within (reduce q)
    exact (reduce_correct q).symm.trans ⟨fun h => ⟨reduce_fixed q,h⟩,And.right⟩⟩

theorem fixed_cover_npHard : NPHard encQuery FixedCover :=
  VertexCover_npComplete.2.trans vertex_cover_to_fixed

theorem P_eq_NP_of_fixed_solver (ask : Query → Bool) (time : ComputableInPolyTime ask encQuery encBool)
    (correct : ∀ q,simplify q.1 = none → (ask q = true ↔ within q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨ask ∘ reduce,time.comp reduce_poly,fun q =>
    ((correct (reduce q) (reduce_fixed q)).trans (reduce_correct q)).symm⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint
