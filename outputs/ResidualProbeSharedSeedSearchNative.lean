import ResidualProbeSharedSeedSearch

/-! The bounded whitelist search is NP-complete with binary names and budgets. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev G := Grouped.encGroups
private abbrev Ns := Grouped.encNames
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Pair := encPair N N
private abbrev Budget := encPair Ns N
abbrev encInstance := encPair C Budget

set_option maxHeartbeats 1100000

theorem pins_poly : ComputableInPolyTime pins Ns R := map ((id' (encIn := N)).prod (const true))

theorem check_witness_poly : ComputableInPolyTime checkWitness (encWithEntries encInstance N) B := by
  let x := fst encInstance Ns
  let witnesses := snd encInstance Ns
  let bound := x.snd'.snd'
  have size := unary_to_binary.comp ((length_list N).comp witnesses)
  have selected := pins_poly.comp witnesses
  have formula := SemanticSupport.FloodClosure.restrictList_poly.comp (x.fst'.prod selected)
  exact bool_and' (binary_le' size bound) ((Probe.scan_poly 0).comp formula)

private theorem whitelist_poly : ComputableInPolyTime (fun x : Instance => x.2.1) encInstance Ns :=
  (snd C Budget).fst'

theorem small_mem_NP : SmallRefutation ∈ NP encInstance :=
  mem_NP_of_subsetWitness whitelist_poly check_witness_poly (fun x _ unique _ => check_witness_exact x unique)

theorem horn_poly : ComputableInPolyTime horn C B := by
  let r := snd C R
  let width := (length_list L).comp r
  let positive := (length_list L).comp ((filter (snd N B)).comp r)
  exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3) && decide ((r.filter Prod.snd).length ≤ 1))
    id' (bool_and' (unary_le' width (const 3)) (unary_le' positive (const 1)))

theorem horn_mem_NP : HornRefutation ∈ NP encInstance := by
  have certify := bool_and' (horn_poly.comp (fst encInstance Ns).fst') check_witness_poly
  have valid := mem_NP_of_subsetWitness (P := fun x s => horn x.1 = true ∧ refutes x s) whitelist_poly certify (by
    intro x names unique _
    simp only [Bool.and_eq_true,Function.comp_apply,check_witness_exact x unique])
  convert valid using 1
  ext x
  constructor
  · rintro ⟨shape,s,allowed,proof⟩
    exact ⟨s,allowed,shape,proof⟩
  · rintro ⟨s,allowed,shape,proof⟩
    exact ⟨shape,s,allowed,proof⟩

theorem graph_groups_poly : ComputableInPolyTime graphGroups encGraph G := by
  have different : ComputableInPolyTime (fun e : Nat × Nat => decide (e.1 ≠ e.2)) Pair B :=
    (bool_not.comp (decide_eq' (fst N N) (snd N N))).of_enc_eq (fun _ => by simp)
  have two := cons' (fst N N) (cons' (snd N N) (const ([] : List Nat)))
  exact (map two).comp ((filter different).comp VertexCover.computableInPolyTime_declaredEdges)

theorem grouped_poly : ComputableInPolyTime (fun p : Grouped.Groups × (List Nat × Nat) => grouped p.1 p.2.1 p.2.2)
    (encPair G Budget) encInstance := by
  let pair := snd G Budget
  have natName : ComputableInPolyTime name N N := (fst N B).comp Grouped.input_poly
  have allowed := (map natName).comp pair.fst'
  exact (Grouped.blocked_poly.comp (fst G Budget)).prod (allowed.prod pair.snd')

theorem reduction_poly : ComputableInPolyTime reduction encVertexCoverInstance encInstance := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have bound : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have list : ComputableInPolyTime Graph.vertices encGraph Ns := by fun_prop
  let vs := list.comp graph
  let group := graph_groups_poly.comp graph
  have distinct := (AutarkyProfile.dedup_poly N).comp vs
  have count := unary_to_binary.comp ((length_list N).comp distinct)
  have limit := binary_le' bound count
  have emit := grouped_poly.comp (group.prod (vs.prod bound))
  apply (limit.ite emit (const noInstance)).of_enc_eq
  intro x
  have equal : x.graph.vertices.dedup.length = x.graph.vertices.toFinset.card := by
    rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simp only [reduction,equal,Function.comp_apply,decide_eq_true_eq]

theorem vertex_cover_reduces : PolyTimeReducible encVertexCoverInstance encInstance VertexCover SmallRefutation :=
  ⟨reduction,reduction_poly,fun x => (reduction_exact x).symm⟩

theorem vertex_cover_reduces_horn : PolyTimeReducible encVertexCoverInstance encInstance VertexCover HornRefutation :=
  ⟨reduction,reduction_poly,fun x => (reduction_horn_exact x).symm⟩

theorem small_npComplete : NPComplete encInstance SmallRefutation :=
  ⟨small_mem_NP,VertexCover_npHard.trans vertex_cover_reduces⟩

theorem horn_npComplete : NPComplete encInstance HornRefutation :=
  ⟨horn_mem_NP,VertexCover_npHard.trans vertex_cover_reduces_horn⟩

theorem horn_mem_P_iff : HornRefutation ∈ P encInstance ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  horn_npComplete.mem_P_iff

theorem P_eq_NP_of_horn_seed_decider (run : Instance → Bool) (runtime : ComputableInPolyTime run encInstance B)
    (correct : ∀ x, horn x.1 = true → (run x = true ↔ x ∈ SmallRefutation)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply horn_npComplete.P_eq_NP_of_mem_P _ enc
  refine ⟨fun x => horn x.1 && run x,bool_and' (horn_poly.comp (fst C Budget)) runtime,?_⟩
  intro x
  symm
  change (horn x.1 && run x) = true ↔ horn x.1 = true ∧ x ∈ SmallRefutation
  rw [Bool.and_eq_true]
  exact and_congr_right (correct x)

end CanonicalResidual.Probe.SharedSeedConsequences.Search
