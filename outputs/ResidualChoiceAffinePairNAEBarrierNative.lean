import ResidualChoiceAffinePairNAEBarrier
import ResidualNAEWireComplexity

/-! The same exact saturation can miss an entire polynomial reduction image. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE

theorem matches_encodeRows (rs : Rows) (unique : ∀ r ∈ rs, r.Nodup) :
    Matches (encodeRows rs) (edgesOf rs) := by
  intro r used
  obtain ⟨names,inside,signsUsed⟩ := List.mem_flatMap.mp used
  have same : names.Perm names.toFinset.toList := (List.perm_ext_iff_of_nodup
    (unique names inside) (Finset.nodup_toList _)).mpr (by simp)
  have edge : names.toFinset ∈ edgesOf rs := mem_edgesOf.mpr ⟨_,inside,rfl⟩
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at signsUsed
  rcases signsUsed with rfl | rfl
  · exact ⟨_,edge,true,same.map _⟩
  · exact ⟨_,edge,false,same.map _⟩

abbrev EscapingInput := {f : CNF Nat //
  f.Nodup ∧ ∃ edges : Hypergraph, Matches f edges ∧ ThreeUniform edges ∧ LargeUnions edges 10}

def encEscaping : EscapingInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans encCNF

def EscapingSAT : Set EscapingInput := {f | f.1.Satisfiable}

noncomputable def compileEscaping (g : EqualityGadget 10) (f : CNF Nat) : CNF Nat :=
  (compileFixed (cap := 8) g f).dedup

theorem compileEscaping_shape (g : EqualityGadget 10) (f : CNF Nat) :
    (compileEscaping g f).Nodup ∧
      ∃ edges : Hypergraph, Matches (compileEscaping g f) edges ∧
        ThreeUniform edges ∧ LargeUnions edges 10 := by
  refine ⟨List.nodup_dedup _,?_⟩
  unfold compileEscaping compileFixed
  split
  · let rs := wiredRows g (f.flatMap NAEEUThreeSAT.clause)
    have rows : ∀ r ∈ rs, r.length = 3 ∧ r.Nodup := fun r hr => wiredRows_shape g _ hr
    exact ⟨edgesOf rs,fun r hr => matches_encodeRows rs (fun q hq => (rows q hq).2) r (List.mem_dedup.mp hr),
      uniform_of_rows rows,wired_expands g _⟩
  · exact ⟨g.core,fun r hr => matches_encode g.core r (List.mem_dedup.mp hr),g.uniform,g.expands⟩

theorem compileEscaping_correct (g : EqualityGadget 10) (f : CNF Nat) :
    (compileEscaping g f).Satisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  (SemanticSupport.PairComponents.Barrier.dedup_sat _).trans (compileFixed_correct g f)

theorem compileEscaping_poly (g : EqualityGadget 10) :
    ComputableInPolyTime (compileEscaping g) encCNF encCNF :=
  AutarkyProfile.uniqueRows_poly.comp (compileFixed_poly g)

theorem escaping_declines (f : EscapingInput) :
    halted f.1 = false ∧ advance f.1 = f.1 ∧ AffinePairSaturation.reject f.1 = false ∧
      ¬ UnitReplay.Derivation f.1 := by
  obtain ⟨nodup,edges,shape,uniform,expand⟩ := f.2
  obtain ⟨live,fixed⟩ := misses_at_fixed_point shape uniform expand nodup
  exact ⟨live,fixed,misses shape uniform expand,no_short_derivation shape uniform expand⟩

theorem escaping_npComplete (g : EqualityGadget 10) : NPComplete encEscaping EscapingSAT := by
  let target (f : CNF Nat) : EscapingInput := ⟨compileEscaping g f,compileEscaping_shape g f⟩
  have native : ComputableInPolyTime target encCNF encEscaping :=
    (compileEscaping_poly g).of_enc_eq (fun _ => rfl)
  have front : PolyTimeReducible encCNF encEscaping PositiveOneInExactThreeSAT EscapingSAT :=
    ⟨target,native,fun f => (compileEscaping_correct g f).symm⟩
  have project : ComputableInPolyTime (fun f : EscapingInput => f.1) encEscaping encCNF := by
    obtain ⟨_,_,code⟩ := (id' : ComputableInPolyTime id encCNF encCNF).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encEscaping encCNF EscapingSAT ThreeSAT := by
    refine ⟨Subtype.val,project,fun f => ⟨fun yes => ⟨?_,yes⟩,And.right⟩⟩
    intro r hr
    obtain ⟨edges,shape,uniform,_⟩ := f.2.2
    obtain ⟨e,he,b,perm⟩ := shape r hr
    rw [perm.length_eq,NAE.row,List.length_map,Finset.length_toList,uniform e he]
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,
    PositiveOneInExactThreeSAT_npComplete.2.trans front⟩

theorem escaping_npComplete_of_expansion {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges 10) (unsat : ¬ ∃ a, Coloring edges a) :
    NPComplete encEscaping EscapingSAT := by
  obtain ⟨g⟩ := exists_equalityGadget uniform expand unsat
  exact escaping_npComplete g

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier
