import ResidualTernaryGuardFeedbackBarrier
import ResidualTernaryGuardFeedbackParityCuts
import ResidualSemanticSupportParityCatalogExamples
import ResidualTernaryGuardFeedbackFano

/-! Odd charge on the 3-by-3 bipartite graph is invisible to the shared binary frame. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.K33

open Cslib Cslib.Logic.PL Cslib.BitString Cslib.Complexity Finset
open CanonicalResidual.SemanticSupport (parityLaw Satisfies)
open ParityCuts.Bipartite
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords)

private def charge (v : Vertex) : Bool := v == 0

private def incident (v : Vertex) : Edge × Edge × Edge :=
  match v.val with
  | 0 => (0,1,2)
  | 1 => (3,4,5)
  | 2 => (6,7,8)
  | 3 => (0,3,6)
  | 4 => (1,4,7)
  | _ => (2,5,8)

private def code (v : Vertex) : Form :=
  let bs := incident v
  SemanticSupport.ParityCatalog.block [bs.1.val,bs.2.1.val,bs.2.2.val] (!charge v)

def raw : Form := (List.finRange 6).flatMap code

private theorem triple_code (x y z : Nat) (p : Bool) (a : Assignment) :
    (SemanticSupport.ParityCatalog.block [x,y,z] (!p)).eval a = true ↔
      (a x ^^ (a y ^^ a z)) = p := by
  cases p <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [SemanticSupport.ParityCatalog.block,SemanticSupport.ParityCatalog.parityWords,bitWords,
      Constraint.forbidClause,wordParity,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz]

private theorem incidence_eq (v : Vertex) : Multigraph.incidence ends v =
    {(incident v).1,(incident v).2.1,(incident v).2.2} := by
  rw [← singleton_cut]
  revert v
  decide +kernel

private theorem code_exact (v : Vertex) (a : Assignment) :
    (code v).eval a = true ↔ parityLaw ends charge v (a ∘ Fin.val) := by
  rw [code,triple_code,parityLaw,incidence_eq,parityOn_eq_sum]
  fin_cases v <;>
    simp [incident,Finset.sum_insert,Finset.sum_singleton,Bool.add_eq_xor]

theorem raw_unsat : ¬ raw.Satisfiable := by
  rintro ⟨a,yes⟩
  have all : ∀ v, parityLaw ends charge v (a ∘ Fin.val) := by
    intro v
    apply (code_exact v a).mp
    exact (CNF.eval_flatMap_eq_true_iff ..).mp yes v (by simp)
  have even := Tseitin.parityOn_univ_eq_false_of_forall all
  have odd : parityOn (univ : Finset Vertex) charge = true := by decide +kernel
  exact Bool.noConfusion (even.symm.trans odd)

private def singletonOf (c : Clause Nat) : Block := Batch.DistinctPrefix.single (tripleOf c)

set_option maxRecDepth 10000 in
private theorem start : prepare raw = ([],raw.map singletonOf) := by decide +kernel

private theorem initial_taut (a : Assignment) : (prepare raw).1.eval a = true := by rw [start]; rfl

private theorem checked : CheckedInput (prepare raw) := load_checked _

set_option maxRecDepth 10000 in
private theorem row_table : raw.all (fun c => decide
    (literals (tripleOf c) = c ∧ (c.map Prod.fst).Nodup)) = true := by decide +kernel

private theorem row_exact {c : Clause Nat} (hc : c ∈ raw) :
    literals (tripleOf c) = c ∧ (c.map Prod.fst).Nodup :=
  of_decide_eq_true (List.all_eq_true.mp row_table c hc)

private theorem block_law {b : Block} (hb : b ∈ (prepare raw).2) :
    ∃ v, ∀ a : Assignment, parityLaw ends charge v (a ∘ Fin.val) → Model b a := by
  rw [start] at hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨v,_,here⟩ := List.mem_flatMap.mp hc
  refine ⟨v,fun a law => (Batch.DistinctPrefix.single_model _ _).mpr ?_⟩
  rw [(row_exact hc).1]
  exact (CNF.eval_eq_true_iff ..).mp ((code_exact v a).mpr law) c here

private def coordinate (v : Nat) : Edge := ⟨v%9,by omega⟩

private def glue (a : Assignment) (t : Edge → Bool) (v : Nat) : Bool :=
  if v < 9 then t (coordinate v) else a v

private theorem glue_read (a : Assignment) (t : Edge → Bool) : glue a t ∘ Fin.val = t := by
  funext e
  simp [glue,coordinate,e.isLt,Nat.mod_eq_of_lt e.isLt]

private theorem glue_keeps {a : Assignment} {t : Edge → Bool} {v : Nat}
    (agree : t (coordinate v) = (a ∘ Fin.val) (coordinate v)) : glue a t v = a v := by
  by_cases inside : v < 9
  · simpa [glue,coordinate,inside,Nat.mod_eq_of_lt inside,Function.comp_def] using agree
  · simp [glue,inside]

private def branch (v : Nat) (p : Bool) (a : Assignment) : Prop :=
  a v = p ∧ Satisfies (parityLaw ends charge) (endpoints (coordinate v)) (a ∘ Fin.val)

theorem patchable : Patchable (prepare raw) branch := by
  refine ⟨fun _ _ _ _ good => good.1,?_,?_,?_⟩
  · intro v _ p
    let a : Assignment := fun _ => p
    obtain ⟨t,base,one,_⟩ := endpoints_extend charge (coordinate v) (coordinate v) (coordinate v) (a ∘ Fin.val)
    exact ⟨glue a t,glue_keeps one,by rwa [glue_read]⟩
  · intro v _ x y a
    obtain ⟨t,base,hx,hy⟩ := endpoints_extend charge (coordinate v) (coordinate x) (coordinate y) (a ∘ Fin.val)
    exact ⟨glue a t v,glue a t,⟨rfl,by rwa [glue_read]⟩,glue_keeps hx,glue_keeps hy⟩
  · intro v _ p b hb c hc x y a before
    obtain ⟨i,lawB⟩ := block_law hb
    obtain ⟨j,lawC⟩ := block_law hc
    obtain ⟨t,base,hv,hx,hy,first,second⟩ := pinned_pair_extends charge (coordinate v) (coordinate x)
      (coordinate y) i j (a ∘ Fin.val) before.2
    exact ⟨glue a t,⟨(glue_keeps hv).trans before.1,by rwa [glue_read]⟩,glue_keeps hx,glue_keeps hy,
      lawB _ (by rwa [glue_read]),lawC _ (by rwa [glue_read])⟩

theorem all_rounds_taut (n : Nat) (a : Assignment) :
    (rounds (prepare raw) n).eval a = true := rounds_taut patchable checked initial_taut n a

private theorem learned_guards (s : State) : guards (learned s) ⊆ guards s := by
  intro v hv
  rcases List.mem_append.mp (List.mem_dedup.mp hv) with frame | bank
  · obtain ⟨r,hr,p,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp frame)
    exact ((BinaryCoreSummary.catalog_spec _ r).mp ((rounds_sublist s _).subset hr)).2 (v,p) lit
  · exact List.mem_dedup.mpr (List.mem_append_right _ bank)

private def obstruction (s : State) (v : Nat) (b : Block) : Bool :=
  !(names b).contains v && (names b).all (fun x => s.2.any fun c => c != b && (names c).contains x)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem obstruction_table :
    (guards (prepare raw)).all (fun v => (prepare raw).2.any (obstruction (prepare raw) v)) = true := by
  decide +kernel

private theorem starting_singletons {b : Block} (hb : b ∈ (prepare raw).2) :
    ∃ r : Row, b = blockFor [r] r.2.1 ∧ Feedback.ThreeDistinct r := by
  rw [start] at hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  let r : Row := (tripleOf c,(0,false))
  refine ⟨r,(Batch.DistinctPrefix.single_block _ 0).symm,?_⟩
  have nd : ((literals (tripleOf c)).map Prod.fst).Nodup := by rw [(row_exact hc).1]; exact (row_exact hc).2
  simpa [r,literals,Feedback.ThreeDistinct,not_or,and_assoc] using nd

theorem declines : attempt raw = none := by
  change finish (learned (prepare raw)) = none
  have valid : CheckedInput (learned (prepare raw)) := learned_checked checked
  have taut : ∀ a : Assignment, (learned (prepare raw)).1.eval a = true :=
    learned_frame_taut (s := prepare raw) patchable checked initial_taut
  apply finish_declines (s := learned (prepare raw)) valid taut
  intro v hv
  have original : v ∈ guards (prepare raw) := learned_guards (prepare raw) hv
  obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp obstruction_table v original)
  rw [obstruction,Bool.and_eq_true] at hit
  have h := hit
  refine ⟨b,hb,by simpa using h.1,?_,starting_singletons hb⟩
  intro x hx
  obtain ⟨c,hc,why⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 x hx)
  have row := Bool.and_eq_true_iff.mp why
  exact ⟨c,hc,bne_iff_ne.mp row.1,List.contains_iff_mem.mp row.2⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem parity_decides : SemanticSupport.ParityCatalog.attempt raw = some false := by decide +kernel

theorem separates :
    attempt CanonicalResidual.NAE.fano = some false ∧
    attempt raw = none ∧ SemanticSupport.ParityCatalog.attempt raw = some false :=
  ⟨Fano.decides,declines,parity_decides⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.K33
