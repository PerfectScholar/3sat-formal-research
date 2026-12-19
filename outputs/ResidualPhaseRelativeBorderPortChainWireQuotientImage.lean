import ResidualPhaseRelativeBorderPortChainWireQuotient
import ResidualPhaseRelativeBorderPortChainLocalWireShape

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open LocalWires (Site point hub helper node owner)

private theorem helper_inj {p q e j : Nat} {s t : Bool} (eq : helper p e s=helper q j t) :
    p=q ∧ e=j ∧ s=t := by
  have tag : s=t := by
    cases s <;> cases t <;> simp [helper] at eq ⊢ <;> omega
  subst t
  have same : Nat.pair p e=Nat.pair q j := by
    unfold helper at eq
    omega
  have both := congrArg Nat.unpair same
  simpa [Nat.unpair_pair] using both

private theorem helper_ne_point (p q e j : Nat) (s : Bool) : helper p e s≠point q j := by
  cases s <;> simp [helper,point] <;> omega

private theorem helper_ne_node (f : CNF Nat) (p q e j : Nat) (s : Bool) : helper p e s≠node f q j := by
  unfold node
  split
  · cases s <;> simp [helper,hub] <;> omega
  · exact helper_ne_point p q e j s

private theorem helper_not_clause (k : Nat) (f : CNF Nat) (i p e : Nat) (s : Bool) :
    helper p e s∉(LocalWires.tableAt k f (.clause i)).scope := by
  rw [LocalWires.clause_scope]
  simp [helper_ne_point]

private theorem no_view_omission (x y z : Nat) (a b c : Bool) :
    view (BlindTriples.omitWord [x,y,z] [a,b,c])=none := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem clause_view (k : Nat) (f : CNF Nat) (i : Nat) :
    view (LocalWires.tableAt k f (.clause i))=none :=
  no_view_omission _ _ _ _ _ _

private abbrev gate (f : CNF Nat) (p e : Nat) (s : Bool) : GateView :=
  (node f p (e+(if s then 1 else 0)),helper p e false,helper p e true)

theorem image_private (k : Nat) (f : CNF Nat) (p e : Nat) :
    privatePair (LocalWires.encode k f) (helper p e false,helper p e true)=true := by
  have distinct : helper p e false≠helper p e true := fun h => Bool.false_ne_true (helper_inj h).2.2
  unfold privatePair
  simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true]
  refine ⟨distinct,?_⟩
  intro c hc
  obtain ⟨site,_,rfl⟩ := List.mem_map.mp hc
  cases site with
  | clause i =>
    simp [peer,mentions,helper_not_clause]
  | gate q j s =>
    let v := gate f q j s
    have seen : view (LocalWires.tableAt k f (.gate q j s))=some v := view_eq.mpr rfl
    by_cases shared : p=q ∧ e=j
    · obtain ⟨rfl,rfl⟩ := shared
      simp [peer,recognizes,seen,v,Ne.symm (helper_ne_node f p p e _ false),
        Ne.symm (helper_ne_node f p p e _ true)]
    · have outside (i : Bool) : helper p e i∉(LocalWires.tableAt k f (.gate q j s)).scope := by
        intro h
        change helper p e i∈[v.1,v.2.1,v.2.2] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h
        · exact helper_ne_node f p q e _ i h
        · exact shared ⟨(helper_inj h).1,(helper_inj h).2.1⟩
        · exact shared ⟨(helper_inj h).1,(helper_inj h).2.1⟩
      simp [peer,mentions,outside]

theorem gate_peels {k : Nat} {f : CNF Nat} {p e : Nat} (hp : p<3*f.length) (he : e≤k) (s : Bool) :
    gate f p e s∈peeled (LocalWires.encode k f) := by
  apply peeled_spec.mpr
  exact ⟨List.mem_map_of_mem (LocalWires.gate_site hp he s),image_private k f p e⟩

theorem residue_image (k : Nat) (f : CNF Nat) :
    residue (LocalWires.encode k f)=(List.range f.length).map (fun i => LocalWires.tableAt k f (.clause i)) := by
  let clauses := (List.range f.length).map Site.clause
  let gates := (List.range (3*f.length)).flatMap (fun p =>
    (List.range (k+1)).flatMap (fun e => [Site.gate p e false,Site.gate p e true]))
  let keep := fun c : Constraint Table Nat => (peel (LocalWires.encode k f) c).isNone
  change ((clauses++gates).map (LocalWires.tableAt k f)).filter keep=_
  have keepClauses : ((clauses.map (LocalWires.tableAt k f)).filter keep)=clauses.map (LocalWires.tableAt k f) := by
    apply List.filter_eq_self.mpr
    intro c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    simp [keep,peel,clause_view]
  have noGates : ((gates.map (LocalWires.tableAt k f)).filter keep)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    obtain ⟨p,_,inner⟩ := List.mem_flatMap.mp hs
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp inner
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    have remove (s : Bool) : peel (LocalWires.encode k f) (LocalWires.tableAt k f (.gate p e s))=
        some (gate f p e s) := peel_eq.mpr ⟨view_eq.mpr rfl,image_private k f p e⟩
    rcases h with rfl | rfl <;> simp [keep,remove]
  rw [List.map_append,List.filter_append,keepClauses,noGates,List.append_nil]
  simp [clauses,List.map_map,Function.comp_def]

theorem rep_tip (k : Nat) (f : CNF Nat) (p : Nat) (hp : p<3*f.length) :
    representative (LocalWires.encode k f) (point p (k+1))=
      representative (LocalWires.encode k f) (hub (owner f p)) := by
  have travel (j : Nat) (hj : j≤k+1) :
      representative (LocalWires.encode k f) (node f p j)=
        representative (LocalWires.encode k f) (hub (owner f p)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he : j≤k := by omega
      have edge := link_spec (gate_peels hp he false) (gate_peels hp he true) rfl
      exact (rep_eq edge).symm.trans (ih (by omega))
  simpa [node] using travel (k+1) le_rfl

private theorem tableOf_relabel (g : Nat → Nat) (r : Clause Nat) :
    (BlindTriples.tableOf r).relabel g=BlindTriples.tableOf (r.relabel g) := by
  simp [BlindTriples.tableOf,BlindTriples.omitWord,Constraint.relabel,Clause.relabel,List.map_map,Function.comp_def]

set_option maxHeartbeats 1300000 in
theorem compact_image {f : CNF Nat} (valid : f.IsExactThreeDistinct) (k : Nat) :
    compact (LocalWires.encode k f) =
      (BlindTriples.encode f).relabel (fun v => representative (LocalWires.encode k f) (hub v)) := by
  let rep := representative (LocalWires.encode k f)
  let g := fun v => rep (hub v)
  have literalRows (i : Nat) (hi : i<f.length) :
      (LocalWires.clauseAt k f i).relabel rep = (f[i]).relabel g := by
    rw [← LocalWires.source_clause valid hi]
    unfold LocalWires.clauseAt Clause.relabel
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j hj
    have small := List.mem_range.mp hj
    have carried := rep_tip k f (3*i+j) (by omega)
    rw [LocalWires.owner_slot f i j small] at carried
    exact Prod.ext carried rfl
  rw [compact,residue_image]
  apply List.ext_getElem
  · simp [CSP.relabel,BlindTriples.encode]
  intro i hi _
  have atIndex : i<f.length := by simpa [CSP.relabel] using hi
  simp only [CSP.relabel,BlindTriples.encode,List.getElem_map,List.getElem_range]
  change (BlindTriples.tableOf (LocalWires.clauseAt k f i)).relabel rep =
    (BlindTriples.tableOf f[i]).relabel g
  rw [tableOf_relabel,tableOf_relabel,literalRows i atIndex]

theorem compact_image_length (k : Nat) (f : CNF Nat) : (compact (LocalWires.encode k f)).length=f.length := by
  rw [compact_length,residue_image,List.length_map,List.length_range]

private theorem peeled_image {k : Nat} {f : CNF Nat} {g : GateView} (used : g∈peeled (LocalWires.encode k f)) :
    ∃ p e s, g=gate f p e s := by
  obtain ⟨s,_,eq⟩ := List.mem_map.mp (peeled_spec.mp used).1
  have parsed : view (LocalWires.tableAt k f s)=some g := view_eq.mpr eq
  cases s with
  | clause i => simp [clause_view] at parsed
  | gate p e right =>
    have valid : view (LocalWires.tableAt k f (.gate p e right))=some (gate f p e right) := view_eq.mpr rfl
    exact ⟨p,e,right,Option.some.inj (parsed.symm.trans valid)⟩

theorem hub_representatives_injective (k : Nat) (f : CNF Nat) :
    Function.Injective (fun v => representative (LocalWires.encode k f) (hub v)) := by
  intro u v eq
  by_contra different
  let state : LocalWires.Values := ⟨fun w => w==u,fun p _ => (owner f p)==u,fun _ _ _ => false⟩
  have atNode (p j : Nat) : state.assignment (node f p j)=((owner f p)==u) := by
    unfold node
    split <;> simp only [LocalWires.assignment_hub,LocalWires.assignment_point,state]
  have agree : ∀ e∈edges (LocalWires.encode k f), state.assignment e.1=state.assignment e.2.1 := by
    intro e used
    obtain ⟨g,hg,h,hh,same,rfl⟩ := edges_spec used
    obtain ⟨p,s,left,rfl⟩ := peeled_image hg
    obtain ⟨q,t,right,rfl⟩ := peeled_image hh
    have keys := helper_inj (congrArg Prod.fst same)
    obtain ⟨rfl,_,_⟩ := keys
    exact (atNode _ _).trans (atNode _ _).symm
  have matchValues := congrArg state.assignment eq
  change state.assignment (representative (LocalWires.encode k f) (hub u))=
    state.assignment (representative (LocalWires.encode k f) (hub v)) at matchValues
  rw [rep_preserves agree,rep_preserves agree] at matchValues
  simp [state,Ne.symm different] at matchValues

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction
