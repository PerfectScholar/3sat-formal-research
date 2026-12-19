import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortLeaf

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.LeafPorts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge Colourable adjacent adjacent_iff adjacent_symm)
open ColourApexFold.TwoPortProjection (Enclosed exterior interior)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.TwoPortProjection.Discovery (available chooseComponent component frame locate mem_available mem_component offer pairs smallComponent)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (Standard)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit


set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
attribute [local irreducible] ComputableInPolyTime

private def baseHost (g : Standard) : ColourGraph := ColourApexFold.TerminalPadding.pad (ColourApexFold.TerminalPadding.base g)

def hardHost (g : Standard) : ColourGraph := ColourApexFold.TerminalPadding.renamed (baseHost g)

private theorem host_ready (g : Standard) : Host.Ready (hardHost g) := by
  have hub : 0 ∈ (baseHost g).1 := ColourApexFold.TerminalPadding.padded_vertices.mpr (Or.inl (by decide))
  have bank : 3 ∈ ColourApexFold.TerminalPadding.bank (ColourApexFold.TerminalPadding.base g) := ColourApexFold.TerminalPadding.mem_bank.mpr (Or.inl (by decide))
  have spare : 3 ∈ (baseHost g).1 := ColourApexFold.TerminalPadding.padded_vertices.mpr (Or.inr (Or.inl bank))
  refine ⟨?_,?_,ColourApexFold.TerminalPadding.mem_old_names.mpr ⟨0,hub,rfl⟩,ColourApexFold.TerminalPadding.mem_old_names.mpr ⟨3,spare,rfl⟩,?_⟩
  · intro v used
    obtain ⟨x,_,rfl⟩ := ColourApexFold.TerminalPadding.mem_old_names.mp used
    simp [ColourApexFold.TerminalPadding.name]
  · intro ⟨x,y⟩ used
    obtain ⟨a,b,edge,rfl,rfl⟩ := ColourApexFold.TerminalPadding.mem_relabel_edges.mp used
    have ends := ColourApexFold.TerminalPadding.pad_scoped (ColourApexFold.TerminalPadding.base_scoped g) (a,b) edge
    exact ⟨ColourApexFold.TerminalPadding.mem_old_names.mpr ⟨a,ends.1,rfl⟩,ColourApexFold.TerminalPadding.mem_old_names.mpr ⟨b,ends.2,rfl⟩⟩
  · change adjacent (ColourApexFold.TerminalPadding.renamed (baseHost g)) (ColourApexFold.TerminalPadding.name 0) (ColourApexFold.TerminalPadding.name 3) = true
    rw [ColourApexFold.TerminalPadding.renamed_adjacency,adjacent_symm]
    exact ColourApexFold.TerminalPadding.bank_hub_joins bank (by decide)

private theorem host_loopless (g : Standard) : Loopless (hardHost g) := by
  intro ⟨x,y⟩ used same
  obtain ⟨a,b,baseEdge,rfl,rfl⟩ := ColourApexFold.TerminalPadding.mem_relabel_edges.mp used
  have sameBase := ColourApexFold.TerminalPadding.name_injective same
  subst b
  exact Bool.noConfusion ((ColourApexFold.TerminalPadding.pad_loopless (ColourApexFold.TerminalPadding.base_loopless g) (ColourApexFold.TerminalPadding.base_scoped g) a).symm.trans
    (adjacent_iff.mpr (Or.inl baseEdge)))

private theorem host_incident (g : Standard) : Incident (hardHost g) := by
  intro v used
  obtain ⟨x,live,rfl⟩ := ColourApexFold.TerminalPadding.mem_old_names.mp used
  have linked : ∃ y, adjacent (baseHost g) x y = true := by
    rcases ColourApexFold.TerminalPadding.padded_vertices.mp live with hub | bank | old
    · exact ⟨3,(adjacent_symm (baseHost g) _ _).trans
        (ColourApexFold.TerminalPadding.bank_hub_joins (ColourApexFold.TerminalPadding.mem_bank.mpr (Or.inl (by decide))) hub)⟩
    · exact ⟨0,ColourApexFold.TerminalPadding.bank_hub_joins bank (by decide)⟩
    · obtain ⟨a,ha,rfl⟩ := ColourApexFold.TerminalPadding.mem_old_names.mp old
      exact ⟨ColourApexFold.TerminalPadding.name a+1,ColourApexFold.TerminalPadding.vertex_cell_joins ha (by simp [ColourApexFold.TerminalPadding.cells])⟩
  obtain ⟨y,edge⟩ := linked
  have renamed := (ColourApexFold.TerminalPadding.renamed_adjacency (baseHost g) x y).trans edge
  rcases adjacent_iff.mp renamed with forward | backward
  · exact ⟨(ColourApexFold.TerminalPadding.name x,ColourApexFold.TerminalPadding.name y),forward,Or.inl rfl⟩
  · exact ⟨(ColourApexFold.TerminalPadding.name y,ColourApexFold.TerminalPadding.name x),backward,Or.inr rfl⟩

private theorem host_nodup (g : Standard) : (hardHost g).1.Nodup :=
  (ColourApexFold.TerminalPadding.pad_nodup (ColourApexFold.TerminalPadding.base_nodup g)).map ColourApexFold.TerminalPadding.name_injective

theorem host_exact (g : Standard) : Colourable (hardHost g) 3 ↔ g ∈ ThreeColoring :=
  (ColourApexFold.TerminalPadding.renamed_exact _).trans
    ((ColourApexFold.TerminalPadding.pad_exact (ColourApexFold.TerminalPadding.base_scoped g)).trans
      ((ColourApexFold.CutFactor.prepare_exact _).trans (ColourApexFold.SquareParityPadding.fromStandard_exact g)))

theorem hard_outside_phase (g : Standard) (same : Bool) :
    0 < phaseCount (outside_ports (hardHost g)) same ↔ g ∈ ThreeColoring :=
  (outside_phase_exact (host_ready g) same).trans (host_exact g)

private theorem below_host {g : ColourGraph} (ready : Host.Ready g) {v : Nat} (small : v < 6) : v ∉ g.1 :=
  fun used => (Nat.not_lt_of_ge (ready.highLabels v used)) small

private theorem sep_vertices_nodup {g : ColourGraph} (ready : Host.Ready g) (unique : g.1.Nodup) :
    (separated g).1.Nodup := by
  have no0 := below_host ready (v := 0) (by decide)
  have no1 := below_host ready (v := 1) (by decide)
  have no2 := below_host ready (v := 2) (by decide)
  have no3 := below_host ready (v := 3) (by decide)
  simp [separated,region,no0,no1,no2,no3,unique]

private theorem first_pair {g : ColourGraph} (unique : (separated g).1.Nodup) :
    ∃ rest,pairs (separated g) = ports :: rest := by
  unfold pairs
  rw [List.dedup_eq_self.mpr unique]
  change ∃ rest, (ColourApexFold.PairQuotient.pool (0::1::2::3::g.1)).filter _ = ports :: rest
  simp only [ColourApexFold.PairQuotient.pool,List.flatMap_cons,List.filter_append,List.filter_cons,List.map_cons,
    Nat.zero_le,decide_true,ite_true]
  simp [ports]

private theorem available_vertices {g : ColourGraph} (ready : Host.Ready g) (unique : (separated g).1.Nodup) :
    available (separated g,ports) = region ++ g.1 := by
  unfold available
  rw [List.dedup_eq_self.mpr unique]
  have keep : g.1.filter (fun v => v != ports.1 && v != ports.2) = g.1 := by
    apply List.filter_eq_self.mpr
    intro v used
    have high := ready.highLabels v used
    have zero : v ≠ 0 := by omega
    have one : v ≠ 1 := by omega
    simp [ports,zero,one]
  change (0::1::2::3::g.1).filter _ = region ++ g.1
  simp only [List.filter_cons] at *
  change 2 :: 3 :: g.1.filter _ = region ++ g.1
  rw [keep]
  rfl

private theorem first_component {g : ColourGraph} (ready : Host.Ready g) (unique : (separated g).1.Nodup) :
    component (frame (separated g,ports),2) = region := by
  let q := frame (separated g,ports)
  have nodes : q.1 = region ++ g.1 := available_vertices ready unique
  have first : 2 ∈ q.1 := by simp [nodes,region]
  have second : 3 ∈ q.1 := by simp [nodes,region]
  have link : (2,3) ∈ q.2 := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_append_left _ (by decide : (2,3) ∈ path),
      Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr first,List.contains_iff_mem.mpr second⟩⟩
  have reachesTwo : Merge.connected q.2 2 2 = true := (Merge.connected_exact _ _ _).mpr .refl
  have reachesThree : Merge.connected q.2 2 3 = true := (Merge.connected_exact _ _ _).mpr
    (.tail .refl (Or.inl link))
  have outside : g.1.filter (Merge.connected q.2 2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v used reach
    have got : v ∈ component (frame (separated g,ports),2) := mem_component.mpr
      ⟨nodes.symm ▸ List.mem_append_right _ used,(Merge.connected_exact _ _ _).mp reach⟩
    have internal := ColourApexFold.TwoPortProjection.Discovery.component_in_enclosure
      (q := (separated g,ports)) (valid_split ready) (by decide : 2 ∈ region) got
    have high := ready.highLabels v used
    simp only [region,List.mem_cons,List.not_mem_nil,or_false] at internal
    omega
  change q.1.filter (Merge.connected q.2 2) = region
  rw [nodes,List.filter_append,outside,List.append_nil]
  simp [region,reachesTwo,reachesThree]

theorem selected_split {g : ColourGraph} (ready : Host.Ready g) (unique : g.1.Nodup) (cap : Nat) (enough : 2 ≤ cap) :
    locate cap (separated g) = some (ports,region) := by
  have uniqueAll := sep_vertices_nodup ready unique
  obtain ⟨rest,pick⟩ := first_pair uniqueAll
  have nodes := available_vertices ready uniqueAll
  have chosen := first_component ready uniqueAll
  have small : smallComponent cap (frame (separated g,ports),2) = some region := by
    unfold smallComponent
    rw [chosen]
    change (if 2 ≤ cap then some region else none) = some region
    rw [ite_eq_left enough]
  have choice : chooseComponent cap (frame (separated g,ports)) = some region := by
    unfold chooseComponent
    change (available (separated g,ports)).findSome? _ = some region
    rw [nodes]
    change (2 :: (3 :: g.1)).findSome? _ = some region
    simp [small]
  unfold locate
  rw [pick]
  simp [offer,choice]

def raw (g : Standard) : CNF Nat := rawColourQuery (separated (hardHost g))

theorem raw_reads_selected_cut (g : Standard) (cap : Nat) (enough : 2 ≤ cap) :
    readColourGraph (paritySource (raw g)) = some (separated (hardHost g)) ∧
      locate cap (separated (hardHost g)) = some (ports,region) := by
  have ready := host_ready g
  have unique := host_nodup g
  constructor
  · unfold raw
    rw [raw_colour_source_exact (separated_incident (host_incident g)),
      read_colour_recovers (separated_scoped ready) (separated_loopless (host_loopless g))]
    rw [List.dedup_eq_self.mpr (sep_vertices_nodup ready unique)]
  · exact selected_split ready unique cap enough

theorem raw_outside_phase_exact (g : Standard) (same : Bool) :
    0 < phaseCount (outerPorts (valid_split (host_ready g))) same ↔ g ∈ ThreeColoring := by
  have transfer {h : ColourGraph} (eq : exterior (separated (hardHost g)) region = h) (live : Ports h ports) :
      phaseCount (outerPorts (valid_split (host_ready g))) same = phaseCount live same := by
    subst h
    rfl
  rw [transfer (exterior_eq (host_ready g)) (outside_ports (hardHost g))]
  exact hard_outside_phase g same

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev J := encPair H (encPair E B)
private abbrev A := encOption N

private theorem base_host_poly : ComputableInPolyTime baseHost encGraph H :=
  ColourApexFold.TerminalPadding.pad_poly.comp (ColourApexFold.CutFactor.prepare_poly.comp ColourApexFold.SquareParityPadding.fromStandard_poly)

theorem host_poly : ComputableInPolyTime hardHost encGraph H :=
  (ColourApexFold.TerminalPadding.old_names_poly.prod ColourApexFold.TerminalPadding.old_edges_poly).comp base_host_poly

private theorem outside_poly : ComputableInPolyTime outside H H :=
  (listAppend' (const (encOut := V) [0,1]) (fst V Es)).prod
    (listAppend' (const (encOut := Es) leaves) (snd V Es))

private theorem separated_poly : ComputableInPolyTime separated H H :=
  (listAppend' (const (encOut := V) [0,1,2,3]) (fst V Es)).prod
    (listAppend' (const (encOut := Es) path) (listAppend' (const (encOut := Es) leaves) (snd V Es)))

theorem raw_poly : ComputableInPolyTime raw encGraph encCNF :=
  raw_colour_query_poly.comp (separated_poly.comp host_poly)

theorem raw_exact (g : Standard) : (raw g).Satisfiable ↔ g ∈ ThreeColoring := by
  have ready := host_ready g
  exact (raw_colour_query_exact _).trans
    ((colour_query_exact (separated_scoped ready) (separated_loopless (host_loopless g))).trans
      ((separated_exact ready).trans (host_exact g)))

def SelectedRawInput (f : CNF Nat) : Prop :=
  (∀ r ∈ f,r.length ≤ 3) ∧
    ∃ h, readColourGraph (paritySource f) = some h ∧ locate 2 h = some (ports,region)

theorem raw_has_selected_cut (g : Standard) : SelectedRawInput (raw g) := by
  obtain ⟨read,pick⟩ := raw_reads_selected_cut g 2 (by decide)
  exact ⟨raw_colour_width _,_,read,pick⟩

def SelectedRawSAT : Set (CNF Nat) :=
  {f | SelectedRawInput f ∧ f.Satisfiable}

theorem selected_raw_reduction : PolyTimeReducible encGraph encCNF ThreeColoring SelectedRawSAT :=
  ⟨raw,raw_poly,fun g =>
    ⟨fun sat => ⟨raw_has_selected_cut g,(raw_exact g).mpr sat⟩,fun sat => (raw_exact g).mp sat.2⟩⟩

theorem selected_raw_npHard : NPHard encCNF SelectedRawSAT :=
  ThreeColoring_npHard.trans selected_raw_reduction

theorem three_sat_to_selected_raw : PolyTimeReducible encCNF encCNF ThreeSAT SelectedRawSAT :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans selected_raw_reduction

def PhasePositive (same : Bool) : Set (ColourGraph × Edge) :=
  {p | ∃ live : Ports p.1 p.2, 0 < phaseCount live same}

theorem leaf_phase_reduction (same : Bool) :
    PolyTimeReducible encGraph (encPair H E) ThreeColoring (PhasePositive same) := by
  refine ⟨fun g => (outside (hardHost g),ports),
    (outside_poly.comp host_poly).prod (const (encOut := E) ports),fun g => ?_⟩
  exact ⟨fun input => ⟨outside_ports _, (hard_outside_phase g same).mpr input⟩,
    fun ⟨_,positive⟩ => (hard_outside_phase g same).mp positive⟩

theorem leaf_phase_npHard (same : Bool) : NPHard (encPair H E) (PhasePositive same) :=
  ThreeColoring_npHard.trans (leaf_phase_reduction same)

def positiveAnswer (a : Option Nat) : Bool := a.elim false fun n => decide (0 < n)

private theorem positive_answer_poly : ComputableInPolyTime positiveAnswer A B :=
  optionElimWithInput (body := fun (_ : Option Nat) n => decide (0 < n)) (id' (encIn := A))
    (const (encOut := B) false) (binary_lt' (const (encOut := N) 0) (snd A N))

theorem P_eq_NP_of_exterior_counter (count : Counter) (exact : ExactCounter count)
    (time : ComputableInPolyTime count J A) (same : Bool)
    (total : ∀ g : Standard, ∃ n, count (outside (hardHost g),ports,same) = some n)
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  let instanceAt (g : Standard) := (outside (hardHost g),ports,same)
  have make : ComputableInPolyTime instanceAt encGraph J :=
    (outside_poly.comp host_poly).prod (const (encOut := encPair E B) (ports,same))
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨fun g => positiveAnswer (count (instanceAt g)),
    positive_answer_poly.comp (time.comp make),fun g => ?_⟩
  obtain ⟨n,answer⟩ := total g
  change g ∈ ThreeColoring ↔ positiveAnswer (count (outside (hardHost g),ports,same)) = true
  rw [answer]
  change g ∈ ThreeColoring ↔ decide (0 < n) = true
  rw [decide_eq_true_eq,exact (outside_ports _) answer,hard_outside_phase g same]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.LeafPorts
