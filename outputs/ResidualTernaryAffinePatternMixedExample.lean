import ResidualTernaryAffinePatternClosure
import ResidualTernaryGuardFeedbackK33
import ResidualSemanticSupportParityCatalogExamples

/-! Two missing parity equations can be recovered from clauses with affine, rather than equal, aliases. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.MixedExample

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Finset
open CanonicalResidual.SemanticSupport
open ParityCuts.Bipartite
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

theorem inspect_mono {f g : Form} {A B : Equations} (rows : f ⊆ g) (equations : A ⊆ B)
    {e : Eqn} (small : e.vars.length ≤ 3) (learned : inspect (A,f) e = true) :
    inspect (B,g) e = true := by
  apply (inspect_exact small).mpr
  intro w size wrong
  have sub {a : Assignment} (model : (pins e.vars w ++ B).Holds a) : (pins e.vars w ++ A).Holds a := by
    rw [holds_append] at model ⊢
    exact ⟨model.1,fun p hp => model.2 p (equations hp)⟩
  apply (covered_exact _ _).mpr
  rcases (covered_exact _ _).mp ((inspect_exact small).mp learned w size wrong) with dead | local'
  · exact .inl fun ⟨a,yes⟩ => dead ⟨a,sub yes⟩
  · obtain ⟨r,hr,s,hs,test⟩ := local'
    exact .inr ⟨r,rows hr,s,rows hs,fun ⟨a,base,first,second⟩ => test ⟨a,sub base,first,second⟩⟩

def scope (i : Vertex) : Names :=
  match i.val with
  | 0 => [0,1,2]
  | 1 => [3,4,5]
  | 2 => [6,7,8]
  | 3 => [0,3,6]
  | 4 => [1,4,7]
  | _ => [2,5,8]

def charge (i : Vertex) : Bool := i == 0

def vertexEquation (i : Vertex) : Eqn := ⟨scope i,charge i⟩

def firstAlias : Eqn := ⟨[9,0,1],false⟩

def secondAlias : Eqn := ⟨[10,3,4],false⟩

def renderEquation (e : Eqn) : Form := ParityCatalog.block e.vars (!e.rhs)

def hideFirst (f : Form) (v w : Nat) : Form :=
  (f.headD []).relabel (fun x => if x = v then w else x) :: f.tail

def code (i : Vertex) : Form :=
  let base := renderEquation (vertexEquation i)
  if i = 0 then hideFirst base 0 9 else if i = 1 then hideFirst base 3 10 else base

def raw : Form := ((List.finRange 6).flatMap code ++ renderEquation firstAlias) ++ renderEquation secondAlias

set_option maxRecDepth 12000 in
private theorem legal : legalize raw = raw := by decide +kernel

set_option maxRecDepth 12000 in
private theorem aliases_seen :
    firstAlias ∈ ParityCatalog.extract raw ∧ secondAlias ∈ ParityCatalog.extract raw := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem old_initial_live :
    let g := Learning.initial (prepare raw)
    let es := QuotientParity.recovered (legalize raw) g
    XORSAT.solve es = true ∧ vertexEquation 0 ∉ es ∧ vertexEquation 1 ∉ es := by
  decide +kernel

private theorem seed_contains {f : Form} {e : Eqn} (found : e ∈ ParityCatalog.extract f) :
    e ∈ seed f := List.mem_append_left _ (List.mem_append_left _ found)

private theorem code_sub (i : Vertex) : code i ⊆ raw := by
  intro r hr
  have listed : r ∈ (List.finRange 6).flatMap code := List.mem_flatMap.mpr ⟨i,by simp,hr⟩
  exact List.mem_append_left _ (List.mem_append_left _ listed)

set_option maxRecDepth 12000 in
private theorem offered_first : vertexEquation 0 ∈ catalog raw.distinctVars :=
  catalog_triple (ns := raw.distinctVars) (x := 0) (y := 1) (z := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) true

set_option maxRecDepth 12000 in
private theorem offered_second : vertexEquation 1 ∈ catalog raw.distinctVars :=
  catalog_triple (ns := raw.distinctVars) (x := 3) (y := 4) (z := 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) false

set_option maxRecDepth 12000 in
private theorem local_first : inspect ([firstAlias],code 0) (vertexEquation 0) = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem local_second : inspect ([secondAlias],code 1) (vertexEquation 1) = true := by decide +kernel

theorem first_recovers_both :
    vertexEquation 0 ∈ rounds raw 1 ∧ vertexEquation 1 ∈ rounds raw 1 := by
  have h0 : inspect (seed raw,raw) (vertexEquation 0) = true :=
    inspect_mono (code_sub 0) (by
      intro e he
      obtain rfl := List.mem_singleton.mp he
      exact seed_contains aliases_seen.1) (by decide) local_first
  have h1 : inspect (seed raw,raw) (vertexEquation 1) = true :=
    inspect_mono (code_sub 1) (by
      intro e he
      obtain rfl := List.mem_singleton.mp he
      exact seed_contains aliases_seen.2) (by decide) local_second
  exact ⟨first_learns offered_first h0,first_learns offered_second h1⟩

set_option maxRecDepth 12000 in
private theorem others_seen (i : Vertex) : i ≠ 0 → i ≠ 1 → vertexEquation i ∈ ParityCatalog.extract raw := by
  revert i
  decide +kernel

private theorem incidence_eq (i : Vertex) : Multigraph.incidence ends i =
    (match i.val with
      | 0 => ({0,1,2} : Finset Edge)
      | 1 => {3,4,5}
      | 2 => {6,7,8}
      | 3 => {0,3,6}
      | 4 => {1,4,7}
      | _ => {2,5,8}) := by
  rw [← singleton_cut]
  revert i
  decide +kernel

private theorem vertex_exact (i : Vertex) (a : Assignment) :
    (vertexEquation i).Holds a ↔ parityOn (Multigraph.incidence ends i) (a ∘ Fin.val) = charge i := by
  rw [parityOn_eq_sum,incidence_eq]
  fin_cases i <;> simp [vertexEquation,AffineEquation.Holds,scope,Finset.sum_insert,Finset.sum_singleton]

theorem first_refutation :
    XORSAT.solve (seed raw ++ rounds raw 1) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro live
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp live
  have laws (i : Vertex) : parityOn (Multigraph.incidence ends i) (a ∘ Fin.val) = charge i := by
    apply (vertex_exact i a).mp
    apply model
    by_cases h0 : i = 0
    · rw [h0]
      exact List.mem_append_right _ first_recovers_both.1
    by_cases h1 : i = 1
    · rw [h1]
      exact List.mem_append_right _ first_recovers_both.2
    exact List.mem_append_left _ (seed_contains (others_seen i h0 h1))
  have even := Tseitin.parityOn_univ_eq_false_of_forall laws
  have odd : parityOn (univ : Finset Vertex) charge = true := by decide +kernel
  exact Bool.noConfusion (even.symm.trans odd)

theorem decides : attempt raw = some false := by
  unfold attempt
  rw [legal]
  apply checked_rejects
  apply Bool.eq_false_of_not_eq_true
  intro live
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp live
  have room : 1 ≤ (plan raw).2.length := by
    change 1 ≤ (catalog raw.distinctVars).length
    rw [catalog_count]
    omega
  have grows : (rounds raw 1).Sublist (close raw) := rounds_grow raw room
  have earlier : (seed raw ++ rounds raw 1).Holds a := by
    have sem := (holds_append _ _ _).mp model
    exact (holds_append _ _ _).mpr ⟨sem.1,fun e he => sem.2 e (grows.subset he)⟩
  have contradiction := (XORSAT.solve_eq_true_iff (seed raw ++ rounds raw 1)).mpr ⟨a,earlier⟩
  exact Bool.noConfusion (first_refutation.symm.trans contradiction)

private def paired : Form := [[(0,true),(1,true)],[(0,false),(1,true)]]

theorem pair_strict :
    inspect ([],paired) (AffineEquation.mk [1] true) = true ∧
    ∀ r ∈ paired, pairTest (pins [1] [false]) r r = false := by
  have both : inspect ([],paired) (AffineEquation.mk [1] true) = true := by decide +kernel
  have neither : paired.all (fun r => !pairTest (pins [1] [false]) r r) = true := by decide +kernel
  refine ⟨both,fun r hr => ?_⟩
  simpa using List.all_eq_true.mp neither r hr

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.MixedExample
