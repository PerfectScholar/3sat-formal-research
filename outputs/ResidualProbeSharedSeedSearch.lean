import ResidualProbeSharedSeedGroupedNative
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-! Selecting a small positive seed set is a different task from checking a chosen set. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups encNames encGroups)

abbrev Instance := CNF Nat × (List Nat × Nat)

def pins (names : List Nat) : Clause Nat := names.map (fun v => (v,true))

def refutes (x : Instance) (s : Finset Nat) : Prop :=
  s.card ≤ x.2.2 ∧ Probe.scan 0 (x.1.restrictList (pins s.toList)) = true

def SmallRefutation : Set Instance := {x | ∃ s : Finset Nat,(∀ v ∈ s,v ∈ x.2.1) ∧ refutes x s}

def checkWitness (q : Instance × List Nat) : Bool :=
  decide (q.2.length ≤ q.1.2.2) && Probe.scan 0 (q.1.1.restrictList (pins q.2))

theorem check_witness_exact (x : Instance) {names : List Nat} (unique : names.Nodup) :
    checkWitness (x,names) = true ↔ refutes x names.toFinset := by
  have same : names.Perm names.toFinset.toList :=
    (List.perm_ext_iff_of_nodup unique (Finset.nodup_toList _)).mpr (by simp)
  have equal := SupportClosure.LinearSeeds.restrict_names_perm same x.1 (fun _ => true)
  change x.1.restrictList (pins names) = x.1.restrictList (pins names.toFinset.toList) at equal
  simp only [checkWitness,refutes,Bool.and_eq_true,decide_eq_true_eq,List.toFinset_card_of_nodup unique,equal]

def horn (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3) && decide ((r.filter Prod.snd).length ≤ 1)

theorem horn_exact (f : CNF Nat) : horn f = true ↔ ∀ r ∈ f,r.length ≤ 3 ∧ (r.filter Prod.snd).length ≤ 1 := by
  simp only [horn,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def HornRefutation : Set Instance := {x | horn x.1 = true ∧ x ∈ SmallRefutation}

theorem grouped_horn (gs : Groups) : horn (Grouped.blocked gs) = true := by
  apply (horn_exact _).mpr
  intro r hr
  refine ⟨Grouped.blocked_width _ r hr,?_⟩
  rcases List.mem_append.mp hr with inside | endRow
  · rcases List.mem_cons.mp inside with rfl | tail
    · simp [Grouped.chainLit]
    · obtain ⟨i,_,localRows⟩ := List.mem_flatMap.mp tail
      rcases List.mem_append.mp localRows with two | three
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp two
        simp [Grouped.implication,Grouped.input,Grouped.gate,opposite]
      · obtain rfl := List.mem_singleton.mp three
        simp [Grouped.step,Grouped.chainLit,Grouped.gate,opposite]
  · obtain rfl := List.mem_singleton.mp endRow
    simp [Grouped.chainLit,opposite]

def name (v : Nat) : Nat := (Grouped.input v).1

theorem name_injective : Function.Injective name := by
  intro a b same
  change 4*a = 4*b at same
  omega

private theorem name_decode (v : Nat) : name v / 4 = v := by
  change (4*v)/4 = v
  omega

def hits (gs : Groups) (s : Finset Nat) : Prop := ∀ g ∈ gs, ∃ v ∈ g,v ∈ s

def grouped (gs : Groups) (allowed : List Nat) (budget : Nat) : Instance :=
  (Grouped.blocked gs,(allowed.map name,budget))

theorem grouped_query_exact (gs : Groups) (s : Finset Nat) :
    Probe.scan 0 ((Grouped.blocked gs).restrictList (pins (s.image name).toList)) = true ↔ hits gs s := by
  have order : (s.image name).toList.Perm (s.toList.map name) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).map name_injective)).mpr (by simp)
  have equal := SupportClosure.LinearSeeds.restrict_names_perm order (Grouped.blocked gs) (fun _ => true)
  change (Grouped.blocked gs).restrictList (pins (s.image name).toList) =
    (Grouped.blocked gs).restrictList (pins (s.toList.map name)) at equal
  have normalized : pins (s.toList.map name) = Grouped.externalPins s.toList := by
    rw [Grouped.externalPins,List.dedup_eq_self.mpr (Finset.nodup_toList _),pins,List.map_map]
    rfl
  rw [equal,normalized,Grouped.scan_exact (Grouped.external_pins_geometry _) (Grouped.external_pins_distinct _),
    Grouped.check_external_iff]
  simp only [hits,Finset.mem_toList]

theorem grouped_iff (gs : Groups) (allowed : List Nat) (budget : Nat) : grouped gs allowed budget ∈ SmallRefutation ↔
    ∃ s : Finset Nat,(∀ v ∈ s,v ∈ allowed) ∧ s.card ≤ budget ∧ hits gs s := by
  constructor
  · rintro ⟨s,whitelist,size,hit⟩
    let decoded := s.image (fun v => v / 4)
    have ok {v : Nat} (used : v ∈ s) : ∃ u ∈ allowed,name u = v := List.mem_map.mp (whitelist v used)
    have image : decoded.image name = s := by
      ext v
      constructor
      · intro h
        obtain ⟨_,came,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨old,used,rfl⟩ := Finset.mem_image.mp came
        obtain ⟨u,_,rfl⟩ := ok used
        rwa [name_decode]
      · intro used
        obtain ⟨u,_,rfl⟩ := ok used
        exact Finset.mem_image.mpr ⟨u,Finset.mem_image.mpr ⟨name u,used,name_decode u⟩,rfl⟩
    have sizeEq : s.card = decoded.card := by rw [← image,Finset.card_image_of_injective _ name_injective]
    refine ⟨decoded,?_,sizeEq ▸ size,?_⟩
    · intro v used
      obtain ⟨old,source,rfl⟩ := Finset.mem_image.mp used
      obtain ⟨u,inside,rfl⟩ := ok source
      rwa [name_decode]
    · apply (grouped_query_exact gs decoded).mp
      rw [image]
      exact hit
  · rintro ⟨s,whitelist,size,hit⟩
    refine ⟨s.image name,?_,?_,(grouped_query_exact gs s).mpr hit⟩
    · intro v used
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp used
      exact List.mem_map_of_mem (whitelist u hu)
    · change (s.image name).card ≤ budget
      simpa only [Finset.card_image_of_injective _ name_injective] using size

def graphGroups (g : Graph) : Groups :=
  ((VertexCover.declaredEdges g).filter (fun e => decide (e.1 ≠ e.2))).map (fun e => [e.1,e.2])

theorem graph_groups_size (g : Graph) : ∀ group ∈ graphGroups g,group.length = 2 := by
  intro group used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem graph_hits_iff (g : Graph) (s : Finset Nat) : hits (graphGroups g) s ↔
    ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, g.toSimpleGraph.Adj u v → u ∈ s ∨ v ∈ s := by
  constructor
  · intro covers u uDecl v vDecl connected
    obtain ⟨apart,raw | raw⟩ := Graph.toSimpleGraph_adj.mp connected
    · have listed : [u,v] ∈ graphGroups g := List.mem_map.mpr ⟨(u,v),List.mem_filter.mpr
        ⟨VertexCover.mem_declaredEdges.mpr ⟨raw,uDecl,vDecl⟩,by simpa using apart⟩,rfl⟩
      obtain ⟨w,there,inCover⟩ := covers _ listed
      simp only [List.mem_cons,List.not_mem_nil,or_false] at there
      rcases there with rfl | rfl
      · exact .inl inCover
      · exact .inr inCover
    · have listed : [v,u] ∈ graphGroups g := List.mem_map.mpr ⟨(v,u),List.mem_filter.mpr
        ⟨VertexCover.mem_declaredEdges.mpr ⟨raw,vDecl,uDecl⟩,by simpa using apart.symm⟩,rfl⟩
      obtain ⟨w,there,inCover⟩ := covers _ listed
      simp only [List.mem_cons,List.not_mem_nil,or_false] at there
      rcases there with rfl | rfl
      · exact .inr inCover
      · exact .inl inCover
  · intro covers r used
    obtain ⟨⟨u,v⟩,filtered,rfl⟩ := List.mem_map.mp used
    obtain ⟨inEdges,apart⟩ := List.mem_filter.mp filtered
    obtain ⟨listed,hu,hv⟩ := VertexCover.mem_declaredEdges.mp inEdges
    have adj : g.toSimpleGraph.Adj u v := Graph.toSimpleGraph_adj.mpr ⟨of_decide_eq_true apart,.inl listed⟩
    rcases covers u hu v hv adj with h | h
    · exact ⟨u,by simp,h⟩
    · exact ⟨v,by simp,h⟩

def noInstance : Instance := grouped [[0,1]] [] 0

theorem no_instance : noInstance ∉ SmallRefutation := by
  intro evidence
  obtain ⟨s,allowed,_,covers⟩ := (grouped_iff [[0,1]] [] 0).mp evidence
  obtain ⟨u,_,picked⟩ := covers [0,1] (by simp)
  exact List.not_mem_nil (allowed u picked)

def reduction (x : VertexCoverInstance) : Instance :=
  if x.k ≤ x.graph.vertices.toFinset.card then grouped (graphGroups x.graph) x.graph.vertices x.k else noInstance

theorem reduction_exact (x : VertexCoverInstance) : reduction x ∈ SmallRefutation ↔ x ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le,reduction]
  split
  · rename_i valid
    rw [grouped_iff,and_iff_right valid]
    constructor
    · rintro ⟨s,whitelist,size,covers⟩
      exact ⟨s,whitelist,(graph_hits_iff _ _).mp covers,size⟩
    · rintro ⟨s,whitelist,covers,size⟩
      exact ⟨s,whitelist,size,(graph_hits_iff _ _).mpr covers⟩
  · rename_i invalid
    exact iff_of_false no_instance (fun h => invalid h.1)

theorem reduction_horn (x : VertexCoverInstance) : horn (reduction x).1 = true := by
  unfold reduction
  split
  · exact grouped_horn _
  · exact grouped_horn _

theorem reduction_pair_groups (x : VertexCoverInstance) : ∃ gs allowed budget,
    reduction x = grouped gs allowed budget ∧ ∀ group ∈ gs,group.length = 2 := by
  unfold reduction
  split
  · exact ⟨graphGroups x.graph,x.graph.vertices,x.k,rfl,graph_groups_size _⟩
  · refine ⟨[[0,1]],[],0,rfl,?_⟩
    intro group occurs
    rw [List.mem_singleton.mp occurs]
    rfl

theorem reduction_horn_exact (x : VertexCoverInstance) : reduction x ∈ HornRefutation ↔ x ∈ VertexCover := by
  change (horn (reduction x).1 = true ∧ reduction x ∈ SmallRefutation) ↔ _
  rw [and_iff_right (reduction_horn x),reduction_exact]

end CanonicalResidual.Probe.SharedSeedConsequences.Search
