import ResidualColourCrownLinkObstruction

namespace CanonicalResidual.ColourApexFold.CrownLinkFrame

open Turing.MultiTapeTM ComputableInPolyTime
open CrownFrame (tip)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es

theorem linked_poly : ComputableInPolyTime linked G G :=
  ((fst V Es).prod (cons' (const (encOut := E) (tip 0,tip 1)) (snd V Es))).comp CrownFrame.frame_poly

end CanonicalResidual.ColourApexFold.CrownLinkFrame

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph Colourable adjacent adjacent_symm)
open ColourApexFold.CrownLift
open ColourApexFold.CrownLinkFrame (linked linked_poly linked_connected linked_scoped linked_incident linked_distinct)
open ColourApexFold.CrownAdmission (tryShrink saturate linked_lift_rejects)

set_option maxHeartbeats 600000

private abbrev G := encPair (encList encNat) (encList (encPair encNat encNat))

private theorem source_edge_distinct {f : CNF Nat} {e : Edge} (used : e ∈ SAT.coloringEdges f) : e.1 ≠ e.2 := by
  simp only [SAT.coloringEdges,SAT.clauseEdges,SAT.stageEdges,SAT.variableEdges,List.mem_append,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with (edge | ⟨x,_,edge⟩) | ⟨⟨cl,i⟩,_,edge | ⟨⟨l,j⟩,_,edge⟩⟩
  · rcases edge with rfl | rfl | rfl <;> decide
  · rcases edge with rfl | rfl | rfl <;> simp [SAT.paletteVertex,SAT.literalVertex,Nat.pair_eq_pair]
  · rcases edge with rfl | rfl | rfl | rfl <;> simp [SAT.paletteVertex,SAT.gadgetVertex,Nat.pair_eq_pair]
  · rcases edge with rfl | rfl | rfl | rfl | rfl <;> simp [SAT.gadgetVertex,SAT.literalVertex,Nat.pair_eq_pair]

theorem compact_source_incident (f : CNF Nat) : WithoutIsolates (compactAttack f) := by
  intro v used
  have inside : v ∈ (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2]) := used
  obtain ⟨e,edge,endpoint⟩ := List.mem_flatMap.mp inside
  have left : e.1 ∈ (compactAttack f).1 := List.mem_flatMap.mpr ⟨e,edge,List.mem_cons_self⟩
  have right : e.2 ∈ (compactAttack f).1 := List.mem_flatMap.mpr ⟨e,edge,List.mem_cons_of_mem _ List.mem_cons_self⟩
  have kept : e ∈ (compactAttack f).2 := by
    refine List.mem_filter.mpr ⟨edge,?_⟩
    simp [ColourApexFold.SquareParityPadding.keep,show e.1 ∈ (SAT.toThreeColoring f).vertices from left,
      show e.2 ∈ (SAT.toThreeColoring f).vertices from right,source_edge_distinct edge]
  rcases List.mem_pair.mp endpoint with rfl | rfl
  · exact ⟨e.2,right,ColourApexFold.adjacent_iff.mpr (.inl kept)⟩
  · exact ⟨e.1,left,ColourApexFold.adjacent_iff.mpr (.inr kept)⟩

def stoppedGraph (k : Nat) (f : CNF Nat) : Graph := lift (k+5) (linked (compactAttack f))

private theorem stopped_base_scope (f : CNF Nat) : ColourApexFold.PairQuotient.ScopedEdges (linked (compactAttack f)) :=
  linked_scoped (ColourApexFold.SquareParityPadding.fromStandard_scoped _)

theorem stopped_graph_exact (k : Nat) (f : CNF Nat) : Colourable (stoppedGraph k f) 3 ↔ f.Satisfiable :=
  (lift_exact _ (t := k+5) (by omega)).trans
    ((ColourApexFold.CrownLinkFrame.linked_exact (ColourApexFold.SquareParityPadding.fromStandard_scoped _)).trans
      (compact_attack_exact f))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem stopped_graph_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => stoppedGraph p.1 p.2) (encPair encUnary encCNF) G := by
  have t := unary_add' (fst encUnary encCNF) (const 5)
  have frame : ComputableInPolyTime (fun p : Nat × CNF Nat => linked (compactAttack p.2)) (encPair encUnary encCNF) G :=
    (linked_poly.comp compact_attack_poly).comp (snd encUnary encCNF)
  exact lift_poly.comp (t.prod frame)

theorem stopped_graph_same_vertices (k : Nat) (f : CNF Nat) :
    (stoppedGraph k f).1 = (hardGraph k f).1 := by
  simp only [stoppedGraph,hardGraph,lift,linked]

theorem stopped_graph_edges (k : Nat) (f : CNF Nat) (e : Edge) :
    e ∈ (stoppedGraph k f).2 ↔ e ∈ (hardGraph k f).2 ∨
      e ∈ crossing (k+5) (ColourApexFold.CrownFrame.tip 0,ColourApexFold.CrownFrame.tip 1) := by
  simp only [stoppedGraph,hardGraph,lift,linked,List.flatMap_cons,List.mem_dedup,List.mem_append,or_comm]

theorem stopped_graph_rejects (k : Nat) (f : CNF Nat) : tryShrink (stoppedGraph k f) = none :=
  linked_lift_rejects (ColourApexFold.SquareParityPadding.fromStandard_scoped _) (compact_source_incident f) (by omega)

theorem stopped_graph_saturation_fixed (k : Nat) (f : CNF Nat) : saturate (stoppedGraph k f) = stoppedGraph k f :=
  ColourApexFold.CrownAdmission.no_step_saturate (List.nodup_dedup _)
    (lift_scoped (stopped_base_scope f) _) (stopped_graph_rejects k f)

theorem stopped_graph_rename_fixed (enc : Nat ↪ Nat) (k : Nat) (f : CNF Nat) :
    let g := ColourApexFold.CrownRecovery.rename enc (stoppedGraph k f)
    saturate g = g := by
  let h := stoppedGraph k f
  let g := ColourApexFold.CrownRecovery.rename enc h
  let e : Edge := (code (ColourApexFold.CrownFrame.tip 0) 0,code (ColourApexFold.CrownFrame.tip 1) 1)
  have frameScope : ColourApexFold.PairQuotient.ScopedEdges h := lift_scoped (stopped_base_scope f) _
  have unique : h.1.Nodup := List.nodup_dedup _
  have uniqueG : g.1.Nodup := unique.map enc.injective
  have scope : ColourApexFold.PairQuotient.ScopedEdges g := by
    intro x hx
    have listed : x ∈ h.2.map (ColourApexFold.CrownRecovery.renameEdge enc) := hx
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp listed
    obtain ⟨left,right⟩ := frameScope old used
    exact ⟨List.mem_map_of_mem left,List.mem_map_of_mem right⟩
  obtain ⟨edge,first,_,c₁,c₂⟩ :=
    ColourApexFold.CrownLinkFrame.link_lift_minimum_closed (compact_source_incident f) (t := k+5) (by omega)
  have liftMin {x : Nat} (least : x ∈ ColourApexFold.CrownRecovery.minimum h) :
      enc x ∈ ColourApexFold.CrownRecovery.minimum g := by
    change enc x ∈ ColourApexFold.CrownRecovery.minimum (ColourApexFold.CrownRecovery.rename enc h)
    rw [ColourApexFold.CrownRecovery.rename_minimum]
    exact List.mem_map_of_mem least
  have preserves {u : Nat}
      (closed_ : ∀ v ∈ h.1,adjacent h u v = true → v ∈ ColourApexFold.CrownRecovery.minimum h) :
      ∀ w ∈ g.1,adjacent g (enc u) w = true → w ∈ ColourApexFold.CrownRecovery.minimum g := by
    intro w live adjacent_
    have seen : w ∈ h.1.map enc := live
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp seen
    exact liftMin (closed_ v hv ((ColourApexFold.CrownRecovery.rename_adjacent enc h u v).symm.trans adjacent_))
  have rejected : tryShrink g = none :=
    ColourApexFold.CrownAdmission.closed_min_edge_rejects uniqueG scope
      (e := ColourApexFold.CrownRecovery.renameEdge enc e) (List.mem_map_of_mem edge)
      (liftMin first) (preserves c₁) (preserves c₂)
  exact ColourApexFold.CrownAdmission.no_step_saturate uniqueG scope rejected

theorem stopped_graph_twin_fixed (k : Nat) (f : CNF Nat) :
    ColourApexFold.OpenTwinQuotient.collapse (stoppedGraph k f) = stoppedGraph k f :=
  lift_twin_quotient_fixed (stopped_base_scope f) (linked_distinct _) (linked_incident _) (by omega)

theorem stopped_graph_connected (k : Nat) (f : CNF Nat) (held : Names) (small : held.length ≤ k) :
    VertexConnected (afterDeletion (stoppedGraph k f) held) :=
  lift_robust_connected (stopped_base_scope f) (linked_connected _) (linked_incident _) held (by omega)

theorem stopped_graph_fresh (k : Nat) (f : CNF Nat) (held : Names) (few : held.length + 2 < k+5) :
    ∃ v ∈ (stoppedGraph k f).1,v ∉ held := by
  have center : 0 ∈ (linked (compactAttack f)).1 := by
    unfold linked
    exact ColourApexFold.CrownFrame.center_live (compactAttack f)
  unfold stoppedGraph
  exact lift_fresh_vertex (g := linked (compactAttack f)) (u := 0) center held few

theorem stopped_graph_neighbour (k : Nat) (f : CNF Nat) (held : Names) (few : held.length + 2 < k+5)
    {v : Nat} (live : v ∈ (stoppedGraph k f).1) :
    ∃ u ∈ (stoppedGraph k f).1,u ∉ held ∧ adjacent (stoppedGraph k f) v u = true :=
  lift_neighbour_avoiding (linked_incident _) held few live

theorem stopped_graph_frame (k : Nat) (f : CNF Nat) : Frame (stoppedGraph k f) := by
  obtain ⟨v,inside,_⟩ := stopped_graph_fresh k f [] (by simp)
  refine ⟨List.nodup_dedup _,lift_scoped (stopped_base_scope f) _,lift_loopless _ _,List.ne_nil_of_mem inside,?_⟩
  intro v hv
  obtain ⟨a,ha,_,va⟩ := stopped_graph_neighbour k f [] (by simp) hv
  obtain ⟨b,hb,ba,vb⟩ := stopped_graph_neighbour k f [a] (by simp) hv
  obtain ⟨c,hc,ca,vc⟩ := stopped_graph_neighbour k f [a,b] (by simp) hv
  have ab : a ≠ b := fun eq => ba (by simp [eq])
  have ac : a ≠ c := fun eq => ca (by simp [eq])
  have bc : b ≠ c := fun eq => ca (by simp [eq])
  exact ⟨a,ha,b,hb,c,hc,ab,ac,bc,va,vb,vc⟩

theorem stopped_graph_rank_lower (k : Nat) (f : CNF Nat) :
    k+5 ≤ (Packets.separate (AffineRelativeBasis.project (state (stoppedGraph k f)))).1.length := by
  have bound := hard_graph_rank_lower k f
  rw [colour_state_compressed_rank] at bound ⊢
  simpa only [stopped_graph_same_vertices] using bound

def FixedCore (k : Nat) (g : Graph) : Prop :=
  saturate g = g ∧ ColourApexFold.OpenTwinQuotient.collapse g = g ∧
    ∀ held : Names,held.length ≤ k → VertexConnected (afterDeletion g held)

theorem stopped_graph_properties (k : Nat) (f : CNF Nat) : FixedCore k (stoppedGraph k f) :=
  ⟨stopped_graph_saturation_fixed k f,stopped_graph_twin_fixed k f,stopped_graph_connected k f⟩

attribute [local irreducible] ComputableInPolyTime encPair encList stoppedGraph in
theorem fixed_core_np_hard (k : Nat) : NPHard G {g | FixedCore k g ∧ Colourable g 3} := by
  have param : ComputableInPolyTime (fun f : CNF Nat => (k,f)) encCNF (encPair encUnary encCNF) :=
    (const (encOut := encUnary) k).prod (id' (encIn := encCNF))
  have map : ComputableInPolyTime (stoppedGraph k) encCNF G := stopped_graph_poly.comp param
  refine CookLevin.SAT_npComplete.2.trans ⟨stoppedGraph k,map,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (stopped_graph_properties k f)).trans (stopped_graph_exact k f)).symm

theorem paired_graph_answer (k : Nat) (f : CNF Nat) : Colourable (stoppedGraph k f) 3 ↔ Colourable (hardGraph k f) 3 :=
  (stopped_graph_exact k f).trans (hard_graph_exact k f).symm

theorem paired_recovery (k : Nat) (f : CNF Nat) :
    (tryShrink (hardGraph k f)).isSome = true ∧ tryShrink (stoppedGraph k f) = none := by
  exact ⟨by simp [hard_graph_shrinks],stopped_graph_rejects k f⟩

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier
