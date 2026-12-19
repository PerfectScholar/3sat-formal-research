import ResidualWideRelativeColourAffineRank

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Report Ready)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_closed)
open TwoTerminal (localRows mem_local)
open PhaseJoin.Cofactor
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)

set_option maxHeartbeats 1100000

def componentGraph (code : Nat ↪ Nat) (g : Graph) (ns : Names) : Graph :=
  (g.1.filter (fun v => ns.contains (code (key v 0))),g.2.filter (fun e => ns.contains (code (key e.1 0))))

private theorem component_vertex {code : Nat ↪ Nat} {g : Graph} {ns : Names} {v : Nat} :
    v ∈ (componentGraph code g ns).1 ↔ v ∈ g.1 ∧ code (key v 0) ∈ ns := by
  simp [componentGraph]

private theorem component_edge {code : Nat ↪ Nat} {g : Graph} {ns : Names} {e : Edge} :
    e ∈ (componentGraph code g ns).2 ↔ e ∈ g.2 ∧ code (key e.1 0) ∈ ns := by
  simp [componentGraph]

private theorem component_hop {f : CNF Nat} {ns : Names} (part : ns ∈ regions f) {x y : Nat}
    (hop : Together f x y) (hx : x ∈ ns) : y ∈ ns := by
  obtain ⟨r,hr,⟨a,ha⟩,⟨b,hb⟩⟩ := hop
  exact region_closed part (mem_local.mpr ⟨hr,(x,a),ha,hx⟩) hb

private theorem component_colour {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (shape : ColourScaffold code g f) (part : ns ∈ regions f) {v : Nat} (hv : v ∈ g.1) (c : Color) :
    code (key v c) ∈ ns ↔ code (key v 0) ∈ ns :=
  ⟨component_hop part (shape.within v hv c 0),component_hop part (shape.within v hv 0 c)⟩

private theorem component_adjacent {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (shape : ColourScaffold code g f) (part : ns ∈ regions f) {v w : Nat} (hv : code (key v 0) ∈ ns)
    (joined : adjacent g v w = true) : code (key w 0) ∈ ns := component_hop part (shape.cross v w joined 0) hv

private theorem nonempty_region {f : CNF Nat} {ns : Names} (part : ns ∈ regions f) : ∃ n,n ∈ ns := by
  obtain ⟨n,active,rfl⟩ := Blocks.block_cases (Incidence.discover_mem.mp part)
  exact ⟨n,Incidence.seed_hit active⟩

theorem component_graph_frame {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (good : Frame g) (shape : ColourScaffold code g f) (part : ns ∈ regions f) : Frame (componentGraph code g ns) := by
  refine ⟨good.vertices_unique.filter _,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨used,head⟩ := component_edge.mp he
    obtain ⟨source,target⟩ := good.edges_scoped e used
    exact ⟨component_vertex.mpr ⟨source,head⟩,component_vertex.mpr ⟨target,component_adjacent shape part head
      ((adjacent_iff ..).mpr (Or.inl used))⟩⟩
  · exact fun e he => good.loopless e (component_edge.mp he).1
  · intro none
    obtain ⟨n,hn⟩ := nonempty_region part
    have active := (Blocks.mem_active.mp (Blocks.block_scope (Incidence.discover_mem.mp part) hn)).1
    obtain ⟨v,hv,c,rfl⟩ := shape.names n active
    have found : v ∈ (componentGraph code g ns).1 := component_vertex.mpr
      ⟨hv,(component_colour shape part hv c).mp hn⟩
    exact List.not_mem_nil (none ▸ found)
  · intro v hv
    obtain ⟨used,inSite⟩ := component_vertex.mp hv
    have retain {w : Nat} (hw : w ∈ g.1) (adj : adjacent g v w = true) :
        w ∈ (componentGraph code g ns).1 ∧ adjacent (componentGraph code g ns) v w = true := by
      have next := component_adjacent shape part inSite adj
      refine ⟨component_vertex.mpr ⟨hw,next⟩,(adjacent_iff ..).mpr ?_⟩
      rcases (adjacent_iff ..).mp adj with edge | edge
      · exact Or.inl (component_edge.mpr ⟨edge,inSite⟩)
      · exact Or.inr (component_edge.mpr ⟨edge,next⟩)
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,ex,ey,ez⟩ := good.neighbors v used
    exact ⟨x,(retain hx ex).1,y,(retain hy ey).1,z,(retain hz ez).1,xy,xz,yz,
      (retain hx ex).2,(retain hy ey).2,(retain hz ez).2⟩

theorem component_exterior {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame g) (reports : ReportsAt code g batch)
    (shape : ColourScaffold code g (Components.scaffold batch))
    (part : ns ∈ regions (Components.scaffold batch)) :
    (Components.piece batch ns).1 = (exterior (componentGraph code g ns)).relabel code := by
  obtain ⟨n,hn⟩ := nonempty_region part
  have notEmpty : ns ≠ [] := List.ne_nil_of_mem hn
  let keep := fun (e : Edge) => ns.contains (code (key e.1 0))
  let fits := fun (r : Clause Nat) => Components.placed ns (r.map Prod.fst)
  have checks (e : Edge) (he : e ∈ g.2) (c : Color) : fits (Clause.relabel code (forbid e c)) = keep e := by
    apply Bool.eq_iff_iff.mpr
    obtain ⟨start,finish⟩ := good.edges_scoped e he
    change Components.placed ns [code (key e.1 c),code (key e.2 c)] = true ↔ ns.contains (code (key e.1 0)) = true
    rw [Components.placed_exact,List.contains_iff_mem]
    constructor
    · rintro ⟨_,h⟩
      exact (component_colour shape part start c).mp (h List.mem_cons_self)
    · intro h
      have other := component_adjacent shape part h ((adjacent_iff ..).mpr (Or.inl he))
      refine ⟨by simp [notEmpty],?_⟩
      intro x hx
      rcases List.mem_pair.mp hx with rfl | rfl
      · exact (component_colour shape part start c).mpr h
      · exact (component_colour shape part finish c).mpr other
  change batch.1.filter fits = (exterior (componentGraph code g ns)).relabel code
  rw [reports.frame]
  change ((g.2.flatMap edgePart).map (Clause.relabel code)).filter fits =
    (((g.2.filter keep).flatMap edgePart).map (Clause.relabel code))
  have filtered (es : List Edge) : (es.filter keep).flatMap edgePart =
      es.flatMap (fun e => if keep e then edgePart e else []) := by
    induction es with
    | nil => rfl
    | cons e rest ih => cases h : keep e <;> simp [h,ih]
  rw [List.filter_map,List.filter_flatMap,filtered]
  congr 1
  apply List.flatMap_congr
  intro e he
  by_cases yes : keep e = true
  · simp only [yes,ite_true]
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact (checks e he c).trans yes
  · have no : keep e = false := Bool.eq_false_iff.mpr yes
    simp only [no]
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp [checks e he c,no]

private theorem report_placed_iff {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report} {v : Nat}
    {ns b : Names} (ready : Ready batch) (hr : r ∈ batch.2) (hv : v ∈ g.1)
    (reported : DataAt code r.2.2 v b) (shape : ColourScaffold code g (Components.scaffold batch))
    (part : ns ∈ regions (Components.scaffold batch)) :
    Components.placed ns r.1 = true ↔ v ∈ (componentGraph code g ns).1 := by
  have namesR := report_scope ready hr reported
  have tag : code (key v 0) ∈ r.1 := namesR.symm ▸ List.mem_map_of_mem ((reported.1 _).mpr (in_scope v 0))
  obtain ⟨x,hx⟩ := nonempty_region part
  rw [Components.placed_exact,component_vertex]
  constructor
  · exact fun ⟨_,sub⟩ => ⟨hv,sub tag⟩
  · rintro ⟨_,seed⟩
    refine ⟨by simp [List.ne_nil_of_mem tag,List.ne_nil_of_mem hx],?_⟩
    intro n hn
    rw [namesR] at hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
    obtain ⟨c,rfl⟩ := scope_mem.mp ((reported.1 _).mp hm)
    exact (component_colour shape part hv c).mpr seed

theorem component_reports {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (part : ns ∈ regions (Components.scaffold batch)) :
    ReportsAt code (componentGraph code g ns) (Components.piece batch ns) := by
  have shape := scaffold_colour_data good ready reports
  refine ⟨component_exterior good reports shape part,?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    obtain ⟨prior,placed⟩ := List.mem_filter.mp hr
    obtain ⟨v,hv,b,reported⟩ := reports.every _ (List.mem_map_of_mem prior)
    exact ⟨v,(report_placed_iff ready prior hv reported shape part).mp placed,b,reported⟩
  · intro v hv
    obtain ⟨d,hd,b,reported⟩ := reports.covers v (component_vertex.mp hv).1
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    have placed := (report_placed_iff ready hr (component_vertex.mp hv).1 reported shape part).mpr hv
    exact ⟨r.2.2,List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,placed⟩),b,reported⟩

theorem component_assembly_rank {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (part : ns ∈ regions (Components.scaffold batch)) :
    ∃ s,Entry.assemble (Components.piece batch ns) = some s ∧
      (componentGraph code g ns).1.length ≤ s.1.length ∧
      (Packets.separate (AffineRelativeBasis.project s)).1.length = (componentGraph code g ns).1.length := by
  let rem := componentGraph code g ns
  have frame : Frame rem := component_graph_frame good (scaffold_colour_data good ready reports) part
  have details := component_reports good ready reports part
  have exterior_live : batch.1.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    rw [reports.frame,CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨e,_,c,rfl⟩ := outside_data hr
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval]
  have pieceReady := Components.piece_ready ready exterior_live (List.mem_cons_of_mem [] part)
  obtain ⟨s,found⟩ := colour_assemble_total frame pieceReady details
  exact ⟨s,found,assembled_rank_lower frame pieceReady details found,
    assembled_compressed_rank_exact frame pieceReady details found⟩

namespace CNFInput

open ColourApexFold.SquareParityPadding (fromStandard keep)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (region_cover)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

private def rootCopy (v : Nat) : Nat := copy (v+1) false 0

private def variableCopy (f : CNF Nat) (x : Nat) : Nat := rootCopy (SAT.literalVertex f (x,true))

private theorem endpoint_vertices {f : CNF Nat} {e : Edge} (used : e ∈ SAT.coloringEdges f) :
    e.1 ∈ (SAT.toThreeColoring f).vertices ∧ e.2 ∈ (SAT.toThreeColoring f).vertices :=
  ⟨List.mem_flatMap.mpr ⟨e,used,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨e,used,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

private theorem palette_present (f : CNF Nat) : rootCopy (SAT.paletteVertex 2) ∈ (attackGraph f).1 := by
  have linked : (SAT.paletteVertex 1,SAT.paletteVertex 2) ∈ SAT.coloringEdges f := by
    simp [SAT.coloringEdges]
  have baseVertex := (endpoint_vertices linked).2
  exact vertex_mem (g := fromStandard (SAT.toThreeColoring f))
    (List.mem_cons_of_mem _ (List.mem_map_of_mem baseVertex)) false 0

private theorem variable_linked (f : CNF Nat) {x : Nat} (hx : x ∈ f.vars) :
    (variableCopy f x,rootCopy (SAT.paletteVertex 2)) ∈ (attackGraph f).2 := by
  let e : Edge := (SAT.literalVertex f (x,true),SAT.paletteVertex 2)
  have linked : e ∈ SAT.coloringEdges f := by
    simp only [SAT.coloringEdges,List.mem_append,List.mem_flatMap]
    exact Or.inl (Or.inr ⟨x,hx,by simp [e,SAT.variableEdges]⟩)
  obtain ⟨left,right⟩ := endpoint_vertices linked
  have diff : e.1 ≠ e.2 := by simp [e,SAT.literalVertex,SAT.paletteVertex,Nat.pair_eq_pair]
  have kept : e ∈ (fromStandard (SAT.toThreeColoring f)).2 := by
    apply List.mem_filter.mpr
    exact ⟨linked,by simp [keep,left,right,diff]⟩
  exact public_used kept 0 0

private theorem variable_copy_inj (f : CNF Nat) {x y : Nat} (hx : x ∈ f.vars)
    (eq : variableCopy f x = variableCopy f y) : x = y := by
  have same : SAT.literalVertex f (x,true)+1 = SAT.literalVertex f (y,true)+1 := (copy_eq.mp eq).1
  have sameLiteral := Nat.add_right_cancel same
  have idx : f.vars.idxOf x = f.vars.idxOf y := by
    unfold SAT.literalVertex at sameLiteral
    exact (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp sameLiteral).2).1
  exact (List.idxOf_inj hx).mp idx

theorem observed_has_large_component (f : CNF Nat) :
    ∃ ns ∈ regions (Components.scaffold (observedRaw f)),
      f.numVars ≤ (componentGraph visibleNames (attackGraph f) ns).1.length := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have ready := (LocalRank.Tables.collect_spec hit).1
  have good := attack_graph_frame f
  have shape := scaffold_colour_data good ready (raw_collected_reports good hit)
  let root := rootCopy (SAT.paletteVertex 2)
  obtain ⟨r,hr,⟨flag,seen⟩,_⟩ := shape.within root (palette_present f) 0 0
  obtain ⟨ns,part,anchor⟩ := region_cover (CNF.mem_vars.mpr ⟨r,hr,flag,seen⟩)
  have contained (x : Nat) (hx : x ∈ f.distinctVars) :
      variableCopy f x ∈ (componentGraph visibleNames (attackGraph f) ns).1 := by
    have edge := variable_linked f (CNF.mem_distinctVars.mp hx)
    have src := (good.edges_scoped _ edge).1
    have adjacent_ : adjacent (attackGraph f) root (variableCopy f x) = true := (adjacent_iff ..).mpr (Or.inr edge)
    exact component_vertex.mpr ⟨src,component_adjacent shape part anchor adjacent_⟩
  have distinct : (f.distinctVars.map (variableCopy f)).Nodup := (CNF.nodup_distinctVars _).map_on
    (fun x hx _ _ eq => variable_copy_inj f (CNF.mem_distinctVars.mp hx) eq)
  have bound := distinct.length_le_of_subset (fun v hv => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact contained x hx)
  exact ⟨ns,part,by simpa only [List.length_map,CNF.length_distinctVars] using bound⟩

theorem observed_component_budget_rejects (f : CNF Nat) {k : Nat} (large : k < f.numVars) :
    ∃ ns ∈ regions (Components.scaffold (observedRaw f)),∃ s,
      Entry.assemble (Components.piece (observedRaw f) ns) = some s ∧
      AffineRelativeBasis.solveBudget k s = none ∧
      AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project s)) = none := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  obtain ⟨ns,part,largePart⟩ := observed_has_large_component f
  obtain ⟨s,found,initial,compressed⟩ := component_assembly_rank (attack_graph_frame f)
    (LocalRank.Tables.collect_spec hit).1 (raw_collected_reports (attack_graph_frame f) hit) part
  have rejects (t : AffineAbsorption.State) (rank : k < t.1.length) : AffineRelativeBasis.solveBudget k t = none := by
    cases h : AffineRelativeBasis.solveBudget k t with
    | none => rfl
    | some _ =>
      have fit := (AffineRelativeBasis.solveBudget_domain k t).mp (by simp [h])
      omega
  exact ⟨ns,part,s,found,rejects _ (large.trans_le (largePart.trans initial)),
    rejects _ (large.trans_le (largePart.trans compressed.ge))⟩

theorem source_variable_budget_test_poly (k : Nat) :
    ComputableInPolyTime (fun f : CNF Nat => Decidable.decide (k < f.numVars)) encCNF encBool := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.length) encCNF encUnary :=
    (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact (unary_lt' (const (encOut := encUnary) k) count).of_enc_eq
    (fun f => by simp only [CNF.length_distinctVars])

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
