import ResidualBinaryOmissionGraphNative
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.SeedAutarky.OmissionGraph

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev OmissionInstance := CNF Nat × (Names × Nat)
abbrev encOmission := encPair encCNF (encPair (encList encNat) encNat)

def LargeOmission : Set OmissionInstance :=
  {x | ∃ s : Finset Nat, (∀ v ∈ s,v ∈ x.2.1) ∧ x.2.2 ≤ s.card ∧ PaysWithout x.1 s.toList}

def simpleEdges (g : Graph) : Edges := (VertexCover.declaredEdges g).filter (fun e => e.1 != e.2)

def reduce (x : IndependentSetInstance) : OmissionInstance :=
  (graphFormula (simpleEdges x.graph),x.graph.vertices,x.m)

set_option maxHeartbeats 900000

theorem reduce_shape (x : IndependentSetInstance) :
    ∀ r ∈ (reduce x).1,r.length = 2 ∧ ∀ l ∈ r,l.2 = true := by
  intro r hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  simp

theorem graph_omission_exact {g : Graph} {s : Finset Nat}
    (inside : ∀ v ∈ s, v ∈ g.vertices) :
    PaysWithout (graphFormula (simpleEdges g)) s.toList ↔ g.toSimpleGraph.IsIndepSet s := by
  rw [graph_realized]
  constructor
  · intro holes u hu v hv apart connected
    obtain ⟨_,edge | edge⟩ := Graph.toSimpleGraph_adj.mp connected
    · have present : (u,v) ∈ simpleEdges g := List.mem_filter.mpr
        ⟨VertexCover.mem_declaredEdges.mpr ⟨edge,inside u hu,inside v hv⟩,bne_iff_ne.mpr apart⟩
      exact (holes _ present).elim (fun h => h (Finset.mem_toList.mpr hu)) (fun h => h (Finset.mem_toList.mpr hv))
    · have present : (v,u) ∈ simpleEdges g := List.mem_filter.mpr
        ⟨VertexCover.mem_declaredEdges.mpr ⟨edge,inside v hv,inside u hu⟩,bne_iff_ne.mpr apart.symm⟩
      exact (holes _ present).elim (fun h => h (Finset.mem_toList.mpr hv)) (fun h => h (Finset.mem_toList.mpr hu))
  · intro independent
    rintro ⟨u,v⟩ used
    obtain ⟨listed,apart⟩ := List.mem_filter.mp used
    have distinct : u ≠ v := bne_iff_ne.mp apart
    have adj : g.toSimpleGraph.Adj u v :=
      Graph.toSimpleGraph_adj.mpr ⟨distinct,Or.inl (VertexCover.mem_declaredEdges.mp listed).1⟩
    by_contra! both
    exact independent (Finset.mem_toList.mp both.1) (Finset.mem_toList.mp both.2) distinct adj

theorem reduce_exact (x : IndependentSetInstance) : reduce x ∈ LargeOmission ↔ x ∈ IndependentSet := by
  rw [mem_IndependentSet_iff]
  constructor
  · rintro ⟨s,inside,big,paid⟩
    have ind := (graph_omission_exact inside).mp paid
    obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq big
    refine ⟨t,fun v hv => inside v (sub hv),?_⟩
    apply (SimpleGraph.isNIndepSet_iff ..).mpr
    exact ⟨fun _ hu _ hv distinct => ind (sub hu) (sub hv) distinct,card⟩
  · rintro ⟨s,inside,h⟩
    obtain ⟨ind,card⟩ := (SimpleGraph.isNIndepSet_iff ..).mp h
    exact ⟨s,inside,card.ge,(graph_omission_exact inside).mpr ind⟩

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev ES := encList E

theorem graph_formula_poly : ComputableInPolyTime graphFormula ES encCNF := by
  let left := (fst N N).prod (const (encOut := encBool) true)
  let right := (snd N N).prod (const (encOut := encBool) true)
  have row : ComputableInPolyTime (fun e : Nat × Nat => [(e.1,true),(e.2,true)]) E BatchBinary.encRow :=
    cons' left (cons' right (const ([] : Clause Nat)))
  exact map row

theorem reduce_poly : ComputableInPolyTime reduce encIndependentSetInstance encOmission := by
  have graph : ComputableInPolyTime IndependentSetInstance.graph encIndependentSetInstance encGraph := by fun_prop
  have target : ComputableInPolyTime IndependentSetInstance.m encIndependentSetInstance N := by fun_prop
  have inventory : ComputableInPolyTime Graph.vertices encGraph (encList N) := by fun_prop
  have noLoop : ComputableInPolyTime (fun e : Nat × Nat => e.1 != e.2) E encBool :=
    bool_not.comp (beq (fst N N) (snd N N))
  have edges : ComputableInPolyTime simpleEdges encGraph ES :=
    (filter noLoop).comp VertexCover.computableInPolyTime_declaredEdges
  exact (graph_formula_poly.comp (edges.comp graph)).prod ((inventory.comp graph).prod target)

theorem large_omission_npHard : NPHard encOmission LargeOmission :=
  IndependentSet_npHard.trans ⟨reduce,reduce_poly,fun x => (reduce_exact x).symm⟩

def positiveBinary (f : CNF Nat) : Bool :=
  f.all fun r => decide (r.length = 2) && r.all Prod.snd

def PositiveLargeOmission : Set OmissionInstance :=
  {x | positiveBinary x.1 = true ∧ x ∈ LargeOmission}

def checkWitness (q : OmissionInstance × Names) : Bool :=
  positiveBinary q.1.1 && (decide (q.1.2.2 ≤ q.2.length) && allows (summarize q.1.1) q.2)

theorem positive_exact (f : CNF Nat) : positiveBinary f = true ↔
    ∀ r ∈ f,r.length = 2 ∧ ∀ l ∈ r,l.2 = true := by
  simp [positiveBinary,List.all_eq_true,Bool.and_eq_true]

theorem check_witness_exact (x : OmissionInstance) (s : Names) (distinct : s.Nodup) :
    checkWitness (x,s) = true ↔ positiveBinary x.1 = true ∧
      x.2.2 ≤ s.toFinset.card ∧ PaysWithout x.1 s.toFinset.toList := by
  have equal : cut x.1 s.toFinset.toList = cut x.1 s := by
    have contains (v : Nat) : s.toFinset.toList.contains v = s.contains v :=
      Bool.eq_iff_iff.mpr (by simp)
    unfold cut
    apply List.map_congr_left
    intro r _
    simp only [keep,contains]
  simp only [checkWitness,Bool.and_eq_true,decide_eq_true_eq,List.toFinset_card_of_nodup distinct,
    PaysWithout,equal]
  apply and_congr_right
  intro yes
  have width : ∀ r ∈ x.1,r.length ≤ 2 := fun r hr => ((positive_exact _).mp yes r hr).1.le
  exact and_congr_right (fun _ => summarize_exact width s)

private theorem positive_poly : ComputableInPolyTime positiveBinary encCNF encBool := by
  let R := BatchBinary.encRow
  let L := BatchBinary.encLit
  let r := snd encCNF R
  let len := (length_list L).comp r
  let same := decide_eq' len (const (2 : Nat))
  let signs := allWithInput (test := fun (_ : CNF Nat × Clause Nat) l => l.2) r (snd (encPair encCNF R) L).snd'
  exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length = 2) && r.all Prod.snd)
    id' (bool_and' same signs)

private theorem check_witness_poly : ComputableInPolyTime checkWitness (encWithEntries encOmission N) encBool := by
  let V := encList N
  let x := fst encOmission V
  let s := snd encOmission V
  let count := unary_to_binary.comp ((length_list N).comp s)
  let enough := binary_le' x.snd'.snd' count
  let valid := allows_poly.comp ((summarize_poly.comp x.fst').prod s)
  exact bool_and' (positive_poly.comp x.fst') (bool_and' enough valid)

theorem positive_omission_mem_NP : PositiveLargeOmission ∈ NP encOmission := by
  have inventory : ComputableInPolyTime (fun x : OmissionInstance => x.2.1) encOmission (encList N) :=
    (snd encCNF (encPair (encList N) N)).fst'
  have valid := mem_NP_of_subsetWitness
    (P := fun x s => positiveBinary x.1 = true ∧ x.2.2 ≤ s.card ∧ PaysWithout x.1 s.toList)
    inventory check_witness_poly (fun x s distinct _ => check_witness_exact x s distinct)
  convert valid using 1
  ext x
  constructor
  · rintro ⟨shape,s,inside,size,paid⟩
    exact ⟨s,inside,shape,size,paid⟩
  · rintro ⟨s,inside,shape,size,paid⟩
    exact ⟨shape,s,inside,size,paid⟩

theorem positive_omission_npComplete : NPComplete encOmission PositiveLargeOmission :=
  ⟨positive_omission_mem_NP,IndependentSet_npHard.trans ⟨reduce,reduce_poly,fun x => by
    change x ∈ IndependentSet ↔ positiveBinary (reduce x).1 = true ∧ reduce x ∈ LargeOmission
    rw [and_iff_right ((positive_exact _).mpr (reduce_shape x)),reduce_exact]⟩⟩

theorem P_eq_NP_of_large_omission (answer : OmissionInstance → Bool)
    (cost : ComputableInPolyTime answer encOmission encBool)
    (correct : ∀ x,(∀ r ∈ x.1,r.length = 2 ∧ ∀ l ∈ r,l.2 = true) →
      (answer x = true ↔ x ∈ LargeOmission)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply IndependentSet_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨answer ∘ reduce,cost.comp reduce_poly,fun x =>
    ((correct (reduce x) (reduce_shape x)).trans (reduce_exact x)).symm⟩

end CanonicalResidual.SeedAutarky.OmissionGraph
