import ResidualPhaseRelativeBorderPortChainWireContraction

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open ParityReach (Edge Reach)

def context (f : Tables) : CNF Nat := nameFormula f.vars

def representative (f : Tables) (v : Nat) : Nat :=
  HornPair.representative (context f) (edges f) v

def compact (f : Tables) : Tables := (residue f).relabel (representative f)

theorem rep_eq {f : Tables} {u v : Nat} {b : Bool} (found : (u,v,b)∈edges f) :
    representative f u=representative f v := by
  obtain ⟨g,hg,_,_,_,link⟩ := edges_spec found
  have here : u=g.1 := congrArg Prod.fst link
  apply HornPair.same_representative found
  rw [context,nameFormula_vars]
  exact List.mem_flatMap.mpr ⟨_,(peeled_spec.mp hg).1,by rw [here]; exact List.mem_cons_self⟩

private theorem reach_preserves {es : List Edge} {a : Nat → Bool} (eq : ∀ e∈es, a e.1=a e.2.1)
    {v : Nat} {m : Nat × Bool} (reachable : Reach es [(v,false)] m) : a m.1=a v := by
  induction reachable with
  | start used =>
    obtain rfl := List.mem_singleton.mp used
    rfl
  | step _ adjacent ih =>
    rcases (ParityReach.adjacent_iff ..).mp adjacent with both | backward
    · exact (eq _ both).symm.trans ih
    · exact (eq _ backward).trans ih

theorem rep_preserves {f : Tables} {a : Nat → Bool} (equal : ∀ e∈edges f, a e.1=a e.2.1) (v : Nat) :
    a (representative f v)=a v := by
  unfold representative HornPair.representative HornPair.assignmentAt
  dsimp only
  cases found : HornPair.pick (HornPair.relative (edges f) v) (context f).distinctVars with
  | none => rfl
  | some u =>
    change a u=a v
    have yes := List.find?_some found
    have covered : (u,false)∈HornPair.relative (edges f) v ∨ (u,true)∈HornPair.relative (edges f) v := by
      simpa only [HornPair.covered,Bool.or_eq_true,List.contains_iff_mem] using yes
    rcases covered with low | high
    · exact reach_preserves equal (HornPair.relative_iff.mp low)
    · exact reach_preserves equal (HornPair.relative_iff.mp high)

theorem compact_model {f : Tables} {a : Nat → Bool} (model : f.eval Table.sem a=true) :
    (compact f).eval Table.sem a=true := by
  rw [compact,CSP.eval_relabel]
  apply List.all_eq_true.mpr
  intro c hc
  exact (Constraint.eval_congr (sem := Table.sem) (fun v _ =>
    rep_preserves (fun _ h => source_edges model h) v)).trans
    (List.all_eq_true.mp model c (List.mem_filter.mp hc).1)

theorem compact_lift {f : Tables} {a : Nat → Bool} (model : (compact f).eval Table.sem a=true) :
    f.eval Table.sem (restore f (a ∘ representative f))=true := by
  apply restore_model ((CSP.eval_relabel Table.sem (representative f) a (residue f)).symm.trans model)
  intro e he
  obtain ⟨u,v,b⟩ := e
  exact congrArg a (rep_eq he)

theorem compact_exact (f : Tables) : (compact f).Satisfiable Table.sem ↔ f.Satisfiable Table.sem :=
  ⟨fun ⟨_,h⟩ => ⟨_,compact_lift h⟩,fun ⟨_,h⟩ => ⟨_,compact_model h⟩⟩

theorem compact_length (f : Tables) : (compact f).length=(residue f).length := List.length_map _

theorem compact_shape {f : Tables} (narrow : ∀ c∈f, c.scope.length≤3)
    (formed : ∀ c∈f, c.rel.wellFormed=true) :
    ∀ d∈compact f, d.scope.length≤3 ∧ d.rel.wellFormed=true := by
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  have which := (List.mem_filter.mp hc).1
  exact ⟨by simpa only [Constraint.relabel,List.length_map] using narrow c which,formed c which⟩

def decideTables (f : Tables) : Option Bool := ScopeConjunction.decideTables (compact f)

theorem decideTables_sound {f : Tables} (narrow : ∀ c∈f, c.scope.length≤3)
    (formed : ∀ c∈f, c.rel.wellFormed=true) {b : Bool} (answer : decideTables f=some b) :
    b=true ↔ f.Satisfiable Table.sem :=
  (ScopeConjunction.decideTables_sound (fun c hc => (compact_shape narrow formed c hc).2)
    (fun c hc => (compact_shape narrow formed c hc).1) answer).trans (compact_exact f)

def solve (net : Network) : Option Bool :=
  if narrow net then
    match decideTables (BinaryExact.unlifted net) with
    | some b => some b
    | none => OverlapSubsumption.solve net
  else none

private theorem unlifted_shape {net : Network} (thin : narrow net=true) :
    ∀ d∈BinaryExact.unlifted net, d.scope.length≤3 ∧ d.rel.wellFormed=true := by
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨gs,hgs,rfl⟩ := List.mem_map.mp hc
  have width := (narrow_iff net).mp thin gs hgs
  exact ⟨(Support.reduce_scope _).length_le.trans width,Support.reduce_formed width⟩

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    cases chosen : decideTables (BinaryExact.unlifted net) with
    | none => exact OverlapSubsumption.solve_sound (by simpa [chosen] using answer)
    | some _ =>
      have result : decideTables (BinaryExact.unlifted net)=some b :=
        chosen.trans (by simpa [chosen] using answer)
      exact (decideTables_sound (fun c hc => (unlifted_shape thin c hc).1)
        (fun c hc => (unlifted_shape thin c hc).2) result).trans (BinaryExact.unlifted_exact thin)
  · simp at answer

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction
