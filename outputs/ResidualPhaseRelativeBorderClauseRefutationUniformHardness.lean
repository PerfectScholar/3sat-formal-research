import ResidualPhaseRelativeBorderClauseRefutationUniform
import ResidualNAEWireComplexity
import ResidualHornPairAllDepthFixtures

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (UniformTernary)

private theorem encoded_uniform {rs : List (List Nat)} (exactThree : ∀ r∈rs, r.length=3 ∧ r.Nodup) :
    UniformTernary (NAE.encodeRows rs) := by
  have signed (r : List Nat) (hr : r∈rs) (b : Bool) :
      (r.map (·,b)).length=3 ∧ ((r.map (·,b)).map Prod.fst).Nodup ∧
        ∃ s : Bool, ∀ l∈r.map (·,b), l.2=s := by
    refine ⟨by simpa using (exactThree r hr).1,?_,b,?_⟩
    · simpa [List.map_map,Function.comp_def] using (exactThree r hr).2
    · intro l hl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
      rfl
  intro r hr
  obtain ⟨names,used,belongs⟩ := List.mem_flatMap.mp hr
  simp only [NAE.signs,List.mem_cons,List.not_mem_nil,or_false] at belongs
  rcases belongs with rfl | rfl
  · exact signed names used true
  · exact signed names used false

theorem fano_uniform : UniformTernary NAE.fano :=
  encoded_uniform (rs := NAE.fanoTriples) (by decide)

theorem fano_unsatisfiable : ¬ NAE.fano.Satisfiable := by
  rintro ⟨a,model⟩
  exact NAE.fano_not_colored ⟨a,(NAE.encodeRows_coloring NAE.fanoTriples a).mp model⟩

theorem unsatisfiable_front_fixed :
    ∃ f : CNF Nat, UniformTernary f ∧ ¬ f.Satisfiable ∧
      sweep f=f ∧ ForcedBatch.restrict f=f ∧ Learn.step f=f :=
  ⟨NAE.fano,fano_uniform,fano_unsatisfiable,uniform_front_fixed fano_uniform⟩

def compileUniform (f : CNF Nat) : CNF Nat :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then
    NAE.encodeRows ((f.flatMap NAEEUThreeSAT.clause).map (List.map Prod.fst))
  else NAE.fano

theorem compileUniform_shape (f : CNF Nat) : UniformTernary (compileUniform f) := by
  by_cases valid : PositiveOneInExactThreeSAT.syntaxCheck f=true
  · rw [compileUniform,ite_eq_left valid]
    apply encoded_uniform
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    obtain ⟨source,used,emitted⟩ := List.mem_flatMap.mp hc
    have exactThree := ((PositiveOneInExactThreeSAT.syntaxCheck_iff f).mp valid).1
    have shape := NAEEUThreeSAT.exact_clause source (exactThree source used) c emitted
    exact ⟨by simpa using shape.1,shape.2⟩
  · simpa only [compileUniform,ite_eq_right valid] using fano_uniform

theorem compileUniform_correct (f : CNF Nat) :
    (compileUniform f).Satisfiable ↔ f∈PositiveOneInExactThreeSAT := by
  rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck]
  by_cases valid : PositiveOneInExactThreeSAT.syntaxCheck f=true
  · have shape := ((PositiveOneInExactThreeSAT.syntaxCheck_iff f).mp valid).1
    let g : CNF Nat := f.flatMap NAEEUThreeSAT.clause
    have positive : OneSAT.positiveCheck g=true := NAE.positive_nae_image f valid
    have compare (a : Nat → Bool) :
        (NAE.encodeRows (g.map (List.map Prod.fst))).eval a=true ↔ g.evalNAE a=true :=
      (NAE.encodeRows_coloring _ a).trans (NAE.positive_coloring g positive a).symm
    have exactOne := (exists_congr compare).trans (NAEEUThreeSAT.naeSatisfiable_formula f shape)
    simpa [compileUniform,valid,g,OneSAT,CNF.Satisfiable] using exactOne
  · simp [compileUniform,valid,fano_unsatisfiable]

theorem compileUniform_poly : ComputableInPolyTime compileUniform encCNF encCNF := by
  let name := fst encNat encBool
  have names := map (map name)
  have source := NAE.listFlatMap_poly NAEEUThreeSAT.computableInPolyTime_clause
  unfold compileUniform
  exact PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (NAE.encodeRows_poly.comp (names.comp source)) (const NAE.fano)

theorem compileUniform_clause_count (f : CNF Nat) (valid : PositiveOneInExactThreeSAT.syntaxCheck f=true) :
    (compileUniform f).length=8*f.length := by
  have doubled (rs : List (List Nat)) : (NAE.encodeRows rs).length=2*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change ((NAE.signs r) ++ NAE.encodeRows rs).length=2*(rs.length+1)
      rw [List.length_append,ih,show (NAE.signs r).length=2 from rfl]
      omega
  have base (g : CNF Nat) : (g.flatMap NAEEUThreeSAT.clause).length=4*g.length := by
    induction g with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,List.length_append,ih,show (NAEEUThreeSAT.clause r).length=4 from rfl]
      simp only [List.length_cons]
      omega
  rw [compileUniform,ite_eq_left valid,doubled,List.length_map,base]
  omega

theorem compileUniform_enters_search (f : CNF Nat) :
    step (compileUniform f)=Search.step (compileUniform f) :=
  uniform_step_eq_search (compileUniform_shape f)

abbrev UniformInput := {f : CNF Nat // UniformTernary f}

def encUniform : UniformInput ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def UniformSAT : Set UniformInput := {f | f.val.Satisfiable}

theorem uniformSAT_npComplete : NPComplete encUniform UniformSAT := by
  let target (f : CNF Nat) : UniformInput := ⟨compileUniform f,compileUniform_shape f⟩
  have native : ComputableInPolyTime target encCNF encUniform :=
    compileUniform_poly.of_enc_eq (fun _ => rfl)
  have front : PolyTimeReducible encCNF encUniform PositiveOneInExactThreeSAT UniformSAT :=
    ⟨target,native,fun f => (compileUniform_correct f).symm⟩
  have project : ComputableInPolyTime (fun f : UniformInput => f.val) encUniform encCNF := by
    obtain ⟨_,_,code⟩ := (id' : ComputableInPolyTime id encCNF encCNF).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encUniform encCNF UniformSAT ThreeSAT :=
    ⟨Subtype.val,project,fun f => ⟨fun h => ⟨fun r hr => (f.2 r hr).1.le,h⟩,And.right⟩⟩
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,PositiveOneInExactThreeSAT_npComplete.2.trans front⟩

theorem P_eq_NP_of_uniform_solver (ask : UniformInput → Bool)
    (native : ComputableInPolyTime ask encUniform encBool)
    (correct : ∀ f, ask f=true ↔ f.val.Satisfiable)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding=NP encoding :=
  uniformSAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨ask,native,fun f => (correct f).symm⟩) encoding

end CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation
