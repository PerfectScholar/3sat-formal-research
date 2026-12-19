import ResidualColourCrownLiftNative
import ResidualColourCrownLiftFixed
import ResidualWideRelativeColourRawStall

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph Colourable adjacent adjacent_symm induced_adjacent)
open ColourApexFold.CrownLift
open Entry.Exterior (Batch)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
open PhaseJoin.Cofactor
open TwoTerminal (mem_local)

private abbrev G := encPair (encList encNat) (encList (encPair encNat encNat))
private abbrev M := encPair XORSAT.encoding encCNF
private abbrev B := encPair encCNF (encList (encPair (encList encNat) (encPair encCNF encCNF)))
private abbrev Input := Nat × CNF Nat
private abbrev I := encPair encUnary encCNF

set_option maxHeartbeats 800000

def hardGraph (k : Nat) (f : CNF Nat) : Graph := lift (k+5) (ColourApexFold.CrownFrame.frame (compactAttack f))

private theorem base_scoped (f : CNF Nat) :
    ColourApexFold.PairQuotient.ScopedEdges (ColourApexFold.CrownFrame.frame (compactAttack f)) :=
  ColourApexFold.CrownFrame.frame_scoped (ColourApexFold.SquareParityPadding.fromStandard_scoped _)

theorem hard_graph_exact (k : Nat) (f : CNF Nat) : Colourable (hardGraph k f) 3 ↔ f.Satisfiable :=
  (lift_exact _ (t := k+5) (by omega)).trans ((ColourApexFold.CrownFrame.frame_exact
    (ColourApexFold.SquareParityPadding.fromStandard_scoped _)).trans (compact_attack_exact f))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem hard_graph_poly : ComputableInPolyTime (fun p : Input => hardGraph p.1 p.2) I G := by
  have count : ComputableInPolyTime (fun p : Input => p.1+5) I encUnary :=
    unary_add' (fst encUnary encCNF) (const 5)
  have compact : ComputableInPolyTime compactAttack encCNF G := compact_attack_poly
  have frame : ComputableInPolyTime (fun p : Input => ColourApexFold.CrownFrame.frame (compactAttack p.2)) I G :=
    (ColourApexFold.CrownFrame.frame_poly.comp compact).comp (snd encUnary encCNF)
  change ComputableInPolyTime (fun p : Input => lift (p.1+5) (ColourApexFold.CrownFrame.frame (compactAttack p.2))) I G
  exact lift_poly.comp (count.prod frame)

theorem hard_graph_distinct (k : Nat) (f : CNF Nat) : DistinctNeighbourhoods (hardGraph k f) :=
  lift_distinct_neighbourhoods (ColourApexFold.CrownFrame.frame_distinct_neighbourhoods _)
    (ColourApexFold.CrownFrame.frame_without_isolates _) (by omega)

theorem hard_graph_twin_fixed (k : Nat) (f : CNF Nat) :
    ColourApexFold.OpenTwinQuotient.collapse (hardGraph k f) = hardGraph k f :=
  lift_twin_quotient_fixed (base_scoped f) (ColourApexFold.CrownFrame.frame_distinct_neighbourhoods _)
    (ColourApexFold.CrownFrame.frame_without_isolates _) (by omega)

theorem hard_graph_connected (k : Nat) (f : CNF Nat) (held : Names) (small : held.length ≤ k) :
    VertexConnected (afterDeletion (hardGraph k f) held) :=
  lift_robust_connected (base_scoped f) (ColourApexFold.CrownFrame.frame_connected _)
    (ColourApexFold.CrownFrame.frame_without_isolates _) held (by omega)

private theorem fresh_graph_vertex (k : Nat) (f : CNF Nat) (held : Names) (small : held.length ≤ k) :
    ∃ v ∈ (hardGraph k f).1,v ∉ held :=
  lift_fresh_vertex (ColourApexFold.CrownFrame.center_live (compactAttack f)) held (by omega)

private theorem graph_neighbour_avoiding (k : Nat) (f : CNF Nat) (held : Names) (small : held.length + 2 < k+5)
    {u : Nat} (live : u ∈ (hardGraph k f).1) :
    ∃ v ∈ (hardGraph k f).1,v ∉ held ∧ adjacent (hardGraph k f) u v = true :=
  lift_neighbour_avoiding (ColourApexFold.CrownFrame.frame_without_isolates _) held small live

theorem hard_graph_frame (k : Nat) (f : CNF Nat) : Frame (hardGraph k f) := by
  have unique : (hardGraph k f).1.Nodup := List.nodup_dedup _
  obtain ⟨root,rootLive,_⟩ := fresh_graph_vertex k f [] (by simp)
  refine ⟨unique,lift_scoped (base_scoped f) _,lift_loopless _ _,List.ne_nil_of_mem rootLive,?_⟩
  intro v hv
  obtain ⟨x,hx,_,vx⟩ := graph_neighbour_avoiding k f [] (by simp) hv
  obtain ⟨y,hy,xy,vy⟩ := graph_neighbour_avoiding k f [x] (by simp) hv
  obtain ⟨z,hz,xz,yz,vz⟩ : ∃ z ∈ (hardGraph k f).1,z ≠ x ∧ z ≠ y ∧ adjacent (hardGraph k f) v z = true := by
    obtain ⟨z,hz,off,vz⟩ := graph_neighbour_avoiding k f [x,y] (by simp) hv
    exact ⟨z,hz,fun eq => off (by simp [eq]),fun eq => off (by simp [eq]),vz⟩
  exact ⟨x,hx,y,hy,z,hz,(show y ≠ x by simpa using xy).symm,xz.symm,yz.symm,vx,vy,vz⟩

theorem hard_graph_rank_lower (k : Nat) (f : CNF Nat) :
    k+5 ≤ (Packets.separate (AffineRelativeBasis.project (state (hardGraph k f)))).1.length := by
  rw [colour_state_compressed_rank]
  let centerLayer := layer (k+5) 0
  have unique : centerLayer.Nodup :=
    List.nodup_range.map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).2)
  have seen : centerLayer ⊆ (hardGraph k f).1.dedup := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact List.mem_dedup.mpr (live_code (ColourApexFold.CrownFrame.center_live _) (List.mem_range.mp hi))
  simpa only [centerLayer,layer,List.length_map,List.length_range] using unique.length_le_of_subset seen

theorem hard_graph_budget_rejects (k : Nat) (f : CNF Nat) :
    AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project (state (hardGraph k f)))) = none := by
  let input := Packets.separate (AffineRelativeBasis.project (state (hardGraph k f)))
  change AffineRelativeBasis.solveBudget k input = none
  cases found : AffineRelativeBasis.solveBudget k input with
  | none => rfl
  | some a =>
    have checked : (AffineRelativeBasis.solveBudget k input).isSome = true := by rw [found]; rfl
    have fit := ((AffineRelativeBasis.solveBudget_domain k input).mp checked).1
    exact (Nat.not_le_of_lt (by omega : k < k+5) ((hard_graph_rank_lower k f).trans fit)).elim

def hardRaw (k : Nat) (f : CNF Nat) : CNF Nat := CNFInput.encode (hardGraph k f)

theorem hard_raw_width (k : Nat) (f : CNF Nat) : ∀ r ∈ hardRaw k f,r.length ≤ 3 := CNFInput.encode_width _

theorem hard_raw_exact (k : Nat) (f : CNF Nat) : (hardRaw k f).Satisfiable ↔ f.Satisfiable :=
  (CNFInput.encode_exact _).trans ((scoped_state_models (hard_graph_frame k f).edges_scoped).trans (hard_graph_exact k f))

theorem hard_raw_poly : ComputableInPolyTime (fun p : Input => hardRaw p.1 p.2) I encCNF :=
  CNFInput.encode_poly.comp hard_graph_poly

def compiled (k : Nat) (f : CNF Nat) : LocalRank.Mixed :=
  (SourceTorso.Context.Affine.compile (hardRaw k f)).getD ([],[])

def observation (k : Nat) (f : CNF Nat) : Batch := (LocalRank.Tables.collect 4 8 (compiled k f)).getD ([],[])

theorem compile_hit (k : Nat) (f : CNF Nat) :
    SourceTorso.Context.Affine.compile (hardRaw k f) = some (CNFInput.compiled (hardGraph k f)) :=
  CNFInput.compile_hit (hard_graph_frame k f)

theorem compiled_form (k : Nat) (f : CNF Nat) : compiled k f = CNFInput.compiled (hardGraph k f) := by
  simp [compiled,compile_hit]

theorem observation_hit (k : Nat) (f : CNF Nat) :
    LocalRank.Tables.collect 4 8 (compiled k f) = some (observation k f) := by
  obtain ⟨b,hit⟩ := CNFInput.compiled_collects (hard_graph_frame k f)
  rw [← compiled_form k f] at hit
  simp [observation,hit]

theorem compiled_poly : ComputableInPolyTime (fun p : Input => compiled p.1 p.2) I M := by
  let run : ComputableInPolyTime SourceTorso.Context.Affine.compile encCNF (encOption M) :=
    SourceTorso.Context.Affine.compile_poly
  exact optionGetDWithInput (run.comp hard_raw_poly) (const (encOut := M) ([],[]))

theorem observation_poly : ComputableInPolyTime (fun p : Input => observation p.1 p.2) I B :=
  optionGetDWithInput ((LocalRank.Tables.collect_poly 4 8).comp compiled_poly) (const (encOut := B) ([],[]))

theorem observation_exact (k : Nat) (f : CNF Nat) :
    (∃ a,Entry.Exterior.Model (observation k f) a) ↔ f.Satisfiable := by
  have hit : SourceTorso.Context.Affine.compile (hardRaw k f) = some (compiled k f) :=
    (compile_hit k f).trans (congrArg some (compiled_form k f).symm)
  exact (LocalRank.Tables.collect_spec (observation_hit k f)).2.trans
    ((SourceTorso.Context.Affine.compile_exact hit).trans (hard_raw_exact k f))

theorem observation_on_raw_image (k : Nat) (f : CNF Nat) : CNFInput.CompilerObserved (observation k f) :=
  ⟨hardRaw k f,compiled k f,hard_raw_width k f,
    (compile_hit k f).trans (congrArg some (compiled_form k f).symm),observation_hit k f⟩

/-- Move surviving partial sites onto fully unheld neighbours before lifting paths. -/
theorem scaffold_one_area {codeNames : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {held cut : Names}
    (shape : ColourScaffold codeNames g f)
    (offSite : ∀ v,v ∉ cut → ∀ c : Color,codeNames (key v c) ∉ held)
    (connected : VertexConnected (afterDeletion g cut))
    (anchor : ∃ v ∈ g.1,v ∉ cut)
    (neighbour : ∀ v ∈ g.1,∃ w ∈ g.1,w ∉ cut ∧ adjacent g v w = true) :
    ∃ area,SharedCutLayout.areas f held = [area] := by
  let out := afterDeletion g cut
  let query := SharedCutLayout.query f held
  have active_exact {x : Nat} : x ∈ Blocks.active query ↔ x ∈ f.distinctVars ∧ x ∉ held := by
    simp [query,Blocks.active,SharedCutLayout.query]
  obtain ⟨root,rootLive,rootOff⟩ := anchor
  let seed := codeNames (key root 0)
  have seedActive : seed ∈ Blocks.active query := by
    obtain ⟨r,hr,⟨b,hb⟩,_⟩ := shape.within root rootLive 0 0
    exact active_exact.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hb⟩),offSite root rootOff 0⟩
  let area := Incidence.atSeed query seed
  have areaUsed : area ∈ SharedCutLayout.areas f held := Incidence.discover_mem.mpr (Incidence.seed_catalogued seedActive)
  have seedIn : seed ∈ area := Incidence.seed_hit seedActive
  have follow {x y : Nat} (hx : x ∈ area) (pair : Together f x y) (off : y ∉ held) : y ∈ area := by
    obtain ⟨r,hr,⟨a,ha⟩,⟨b,hb⟩⟩ := pair
    have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hb⟩)
    have okay := (Blocks.mem_active.mp (active_exact.mpr ⟨live,off⟩)).2
    exact Incidence.catalogue_closed (Incidence.discover_mem.mp areaUsed) r
      (mem_local.mpr ⟨hr,(x,a),ha,hx⟩) (y,b) hb okay
  have edgeEnds {e : Edge} (he : e ∈ out.2) : e.1 ∈ out.1 ∧ e.2 ∈ out.1 := by
    have checked := Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2
    exact ⟨List.contains_iff_mem.mp checked.1,List.contains_iff_mem.mp checked.2⟩
  have aboard {v : Nat} (walk : VertexWalk out root v) : codeNames (key v 0) ∈ area := by
    induction walk with
    | refl => exact seedIn
    | @tail u w _ step ih =>
      have ends : u ∈ out.1 ∧ w ∈ out.1 :=
        (ColourApexFold.adjacent_iff.mp step).elim (fun h => edgeEnds h) (fun h => (edgeEnds h).symm)
      have edge := (induced_adjacent ends.1 ends.2).symm.trans step
      exact follow ih (shape.cross u w edge 0) (offSite w (survives_code.mp ends.2).2 0)
  have allNames {n : Nat} (live : n ∈ f.distinctVars) (off : n ∉ held) : n ∈ area := by
    obtain ⟨v,hv,c,rfl⟩ := shape.names n live
    obtain ⟨w,hw,clear,edge⟩ := neighbour v hv
    have path := connected root (survives_code.mpr ⟨rootLive,rootOff⟩) w (survives_code.mpr ⟨hw,clear⟩)
    have middle := follow (aboard path) (shape.within w hw 0 c) (offSite w clear c)
    exact follow middle (shape.cross w v ((adjacent_symm g w v).trans edge) c) off
  have equalArea {other : Names} (hOther : other ∈ SharedCutLayout.areas f held) : other = area := by
    obtain ⟨x,hx⟩ := cut_seed_name hOther
    have present := cut_membership hOther hx
    exact Blocks.overlap_equal (Incidence.catalogue_ready _) (Incidence.discover_mem.mp hOther)
      (Incidence.discover_mem.mp areaUsed) hx (allNames (CNF.mem_distinctVars.mpr present.1) present.2)
  refine ⟨area,?_⟩
  cases layout : SharedCutLayout.areas f held with
  | nil => simp [layout] at areaUsed
  | cons head rest =>
    have he : head = area := equalArea (by rw [layout]; exact List.mem_cons_self)
    have noDup : (SharedCutLayout.areas f held).Nodup := Incidence.discover_nodup _
    rw [layout,List.nodup_cons,he] at noDup
    have noTail : rest = [] := List.eq_nil_iff_forall_not_mem.mpr (fun r hr =>
      noDup.1 (equalArea (by rw [layout]; exact List.mem_cons_of_mem _ hr) ▸ hr))
    simp [he,noTail]

def NoSmallCut (k : Nat) (b : Batch) : Prop :=
  ∀ held : Names,held.length ≤ k → ∃ area,SharedCutLayout.areas (Components.scaffold b) held = [area]

theorem observation_no_small_cut (k : Nat) (f : CNF Nat) : NoSmallCut k (observation k f) := by
  intro held small
  have hit := observation_hit k f
  rw [compiled_form k f] at hit
  have shape := scaffold_colour_data (hard_graph_frame k f) (LocalRank.Tables.collect_spec hit).1
    (CNFInput.raw_collected_reports (hard_graph_frame k f) hit)
  let cut := held.map (· / 6)
  have short : cut.length ≤ k := by simpa [cut] using small
  have decode (v : Nat) (c : Color) : CNFInput.visibleNames (key v c) / 6 = v := by
    change 2 * (3*v+c.val) / 6 = v
    omega
  refine scaffold_one_area shape (cut := cut) (fun v away c seen => ?_)
    (hard_graph_connected k f cut short) (fresh_graph_vertex k f cut short)
    (fun v hv => graph_neighbour_avoiding k f cut (by omega) hv)
  apply away
  exact List.mem_map.mpr ⟨_,seen,decode v c⟩

attribute [local irreducible] ComputableInPolyTime encPair encList observation in
theorem observation_at_poly (k : Nat) : ComputableInPolyTime (observation k) encCNF B := by
  have parameter : ComputableInPolyTime (fun f : CNF Nat => (k,f)) encCNF I :=
    (const (encOut := encUnary) k).prod (id' (encIn := encCNF))
  exact observation_poly.comp parameter

attribute [local irreducible] ComputableInPolyTime encPair encList observation in
theorem resistant_observation_np_hard (k : Nat) :
    NPHard B {b | (CNFInput.CompilerObserved b ∧ NoSmallCut k b) ∧ ∃ a,Entry.Exterior.Model b a} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨observation k,observation_at_poly k,fun f => ?_⟩
  have covered := And.intro (observation_on_raw_image k f) (observation_no_small_cut k f)
  exact mem_SAT.trans ((and_iff_right covered).trans (observation_exact k f)).symm

attribute [local irreducible] ComputableInPolyTime encPair encList observation in
theorem P_eq_NP_of_resistant_solver (k : Nat) (solve : Batch → Bool)
    (native : ComputableInPolyTime solve B encBool)
    (correct : ∀ b,CNFInput.CompilerObserved b → NoSmallCut k b →
      (solve b = true ↔ ∃ a,Entry.Exterior.Model b a))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ observation k,native.comp (observation_at_poly k),fun f => ?_⟩
  have decision := correct _ (observation_on_raw_image k f) (observation_no_small_cut k f)
  exact mem_SAT.trans (decision.trans (observation_exact k f)).symm

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier
