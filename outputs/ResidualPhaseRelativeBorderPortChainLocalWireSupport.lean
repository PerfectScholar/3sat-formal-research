import ResidualPhaseRelativeBorderPortChainLocalWires

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires

open Cslib.Logic.PL Cslib.Logic.PL.CSP

def JointSupport (k : Nat) (f : Tables) : Prop :=
  ∀ c∈f, ∀ w∈c.rel.rows, ∀ g : Tables, g ⊆ f → g.length≤k →
    ∃ a : Nat → Bool, c.scope.map a=w ∧ g.eval Table.sem a=true

private def touched (ss : List Site) (p : Nat) : List Nat :=
  ss.filterMap fun s =>
    match s with
    | .clause _ => none
    | .gate q e _ => if q=p then some e else none

private theorem gate_touched {ss : List Site} {p e : Nat} {right : Bool}
    (used : Site.gate p e right∈ss) : e∈touched ss p :=
  List.mem_filterMap.mpr ⟨_,used,by simp⟩

private theorem missing {ss : List Site} {k : Nat} (small : ss.length≤k) (p : Nat) :
    ∃ e, e≤k ∧ e∉touched ss p := by
  by_contra full
  have cover : Finset.range (k+1) ⊆ (touched ss p).toFinset := by
    intro e he
    apply List.mem_toFinset.mpr
    by_contra h
    exact full ⟨e,by have := Finset.mem_range.mp he; omega,h⟩
  have size : (touched ss p).toFinset.card≤ss.length :=
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  have grows := Finset.card_le_card cover
  rw [Finset.card_range] at grows
  omega

private noncomputable def cut {ss : List Site} {k : Nat} (small : ss.length≤k) (p : Nat) : Nat :=
  (missing small p).choose

private theorem cut_bound {ss : List Site} {k : Nat} (small : ss.length≤k) (p : Nat) :
    cut small p≤k := (missing small p).choose_spec.1

private theorem edge_uncut {ss : List Site} {k : Nat} (small : ss.length≤k) {p e : Nat} {right : Bool}
    (used : Site.gate p e right∈ss) : e≠cut small p := by
  have ruled : cut small p∉touched ss p := (missing small p).choose_spec.2
  exact fun eq => ruled (eq ▸ gate_touched used)

private def wireValue (f : CNF Nat) (splitAt : Nat → Nat) (base ports : Nat → Bool) (p j : Nat) : Bool :=
  if j≤splitAt p then base (owner f p) else ports p

private def localValues (f : CNF Nat) (splitAt : Nat → Nat) (base ports : Nat → Bool)
    (override : Nat → Nat → Bool → Option Bool) : Values :=
  let v := wireValue f splitAt base ports
  ⟨base,v,fun p e b => (override p e b).getD (if b then false else v p e)⟩

private theorem node_value (f : CNF Nat) (splitAt : Nat → Nat) (base ports : Nat → Bool)
    (override : Nat → Nat → Bool → Option Bool) (p j : Nat) :
    (localValues f splitAt base ports override).assignment (node f p j)=
      wireValue f splitAt base ports p j := by
  unfold node
  split
  · rename_i h
    subst j
    simp [localValues,wireValue]
  · simp only [assignment_point,localValues]

private theorem port_value {ss : List Site} {k : Nat} (small : ss.length≤k) (f : CNF Nat)
    (base ports : Nat → Bool) (override : Nat → Nat → Bool → Option Bool) (p : Nat) :
    (localValues f (cut small) base ports override).assignment (point p (k+1))=ports p := by
  have earlier := cut_bound small p
  have notBefore : ¬k+1≤cut small p := by omega
  simp [localValues,wireValue,notBefore]

private theorem gate_default {ss : List Site} {k : Nat} (small : ss.length≤k) (f : CNF Nat)
    (base ports : Nat → Bool) (override : Nat → Nat → Bool → Option Bool)
    {p e : Nat} {right : Bool} (used : Site.gate p e right∈ss)
    (normal : ∀ b, override p e b=none) :
    (tableAt k f (.gate p e right)).eval Table.sem (localValues f (cut small) base ports override).assignment=true := by
  apply (gate_eval ..).mpr
  rw [node_value]
  simp only [assignment_helper,localValues,normal,Option.getD_none,ite_true,Bool.or_false]
  have diff := edge_uncut small used
  have same : (e+(if right then 1 else 0)≤cut small p) ↔ e≤cut small p := by
    cases right
    · simp
    · simp
      omega
  simp [wireValue,same]

private theorem three_bits {w : List Bool} (len : w.length=3) : ∃ a b c, w=[a,b,c] := by
  rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · omega
  · omega
  · omega
  have nil : tail=[] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨a,b,c,congrArg (fun t => a::b::c::t) nil⟩

private theorem clause_formed (f : CNF Nat) (k i : Nat) :
    (tableAt k f (.clause i)).rel.wellFormed=true := by
  apply Table.wellFormed_eq_true.mpr
  intro w hw
  exact (mem_bitWords ..).mp (List.mem_filter.mp hw).1

private theorem clause_root {ss : List Site} {k : Nat} (small : ss.length≤k) (f : CNF Nat) (i : Nat)
    {w : List Bool} (row : w∈(tableAt k f (.clause i)).rel.rows) :
    ∃ a : Nat → Bool, (tableAt k f (.clause i)).scope.map a=w ∧
      ∀ s∈ss, (tableAt k f s).eval Table.sem a=true := by
  have len := Table.wellFormed_eq_true.mp (clause_formed f k i) w row
  obtain ⟨b₀,b₁,b₂,rfl⟩ := three_bits len
  let ports (p : Nat) := if p/3=i then ([b₀,b₁,b₂] : List Bool).getD (p%3) false else sign f p
  let state := localValues f (cut small) (fun _ => false) ports (fun _ _ _ => none)
  have read (p : Nat) : state.assignment (point p (k+1))=ports p :=
    port_value small f _ _ _ p
  have root : (tableAt k f (.clause i)).scope.map state.assignment=[b₀,b₁,b₂] := by
    rw [clause_scope]
    simp only [List.map_cons,List.map_nil,read]
    have first : (3*i)/3=i ∧ (3*i)%3=0 := by omega
    have second : (3*i+1)/3=i ∧ (3*i+1)%3=1 := by omega
    have third : (3*i+2)/3=i ∧ (3*i+2)%3=2 := by omega
    simp [ports,first.1,first.2,second.1,second.2,third.1,third.2]
  refine ⟨state.assignment,root,fun s hs => ?_⟩
  cases s with
  | clause j =>
    by_cases same : j=i
    · subst j
      exact Table.sem_eq_true.mpr ⟨clause_formed f k i,root.symm ▸ row⟩
    · apply (occurrence_eval _ k f j).mpr
      refine ⟨0,by decide,?_⟩
      rw [read]
      have position : (3*j+0)/3=j := by omega
      simp only [ports,position,same,ite_false]
      exact sign_slot f j 0 (by decide)
  | gate p e right => exact gate_default small f _ _ _ hs (fun _ => rfl)

private theorem gate_root {ss : List Site} {k : Nat} (small : ss.length≤k) (f : CNF Nat) (p e : Nat)
    (right : Bool) {w : List Bool} (row : w∈(tableAt k f (.gate p e right)).rel.rows) :
    ∃ a : Nat → Bool, (tableAt k f (.gate p e right)).scope.map a=w ∧
      ∀ s∈ss, (tableAt k f s).eval Table.sem a=true := by
  obtain ⟨b,x,y,rfl,disjunction⟩ := or_row row
  let base (v : Nat) := if v=owner f p then b else false
  let ports (q : Nat) := if q=p then b else sign f q
  let override (q j : Nat) (h : Bool) := if q=p ∧ j=e then some (if h then y else x) else none
  let state := localValues f (cut small) base ports override
  have rootValue (j : Nat) : state.assignment (node f p j)=b := by
    change (localValues f (cut small) base ports override).assignment (node f p j)=b
    rw [node_value]
    simp [wireValue,base,ports]
  have first : state.assignment (helper p e false)=x := by simp [state,localValues,override]
  have second : state.assignment (helper p e true)=y := by simp [state,localValues,override]
  refine ⟨state.assignment,?_,fun s hs => ?_⟩
  · change [state.assignment (node f p (e+(if right then 1 else 0))),
      state.assignment (helper p e false),state.assignment (helper p e true)]=[b,x,y]
    rw [rootValue,first,second]
  · cases s with
    | clause i =>
      let j := if 3*i=p then 1 else 0
      have smallJ : j<3 := by unfold j; split <;> decide
      have other : 3*i+j≠p := by unfold j; split <;> omega
      have read : state.assignment (point (3*i+j) (k+1))=ports (3*i+j) :=
        port_value small f base ports override _
      apply (occurrence_eval _ k f i).mpr
      exact ⟨j,smallJ,by rw [read]; simp [ports,other,sign_slot f i j smallJ]⟩
    | gate q j later =>
      by_cases same : q=p ∧ j=e
      · obtain ⟨rfl,rfl⟩ := same
        exact (gate_eval ..).mpr (by rw [rootValue,first,second,disjunction])
      · exact gate_default small f base ports override hs (fun h => by simp [override,same])

private theorem lift_sites {k : Nat} {f : CNF Nat} {g : Tables} (sub : g⊆encode k f) :
    ∃ ss : List Site, ss.map (tableAt k f)=g := by
  induction g with
  | nil => exact ⟨[],rfl⟩
  | cons c tail ih =>
    obtain ⟨s,_,eq⟩ := List.mem_map.mp (sub List.mem_cons_self)
    obtain ⟨ss,same⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    exact ⟨s::ss,by simp [eq,same]⟩

theorem encode_jointSupport (k : Nat) (f : CNF Nat) : JointSupport k (encode k f) := by
  intro c hc w hw g hg bound
  obtain ⟨ss,rfl⟩ := lift_sites hg
  have small : ss.length≤k := by simpa only [List.length_map] using bound
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
  have all : ∃ a : Nat → Bool, (tableAt k f s).scope.map a=w ∧
      ∀ t∈ss, (tableAt k f t).eval Table.sem a=true := by
    cases s with
    | clause i => exact clause_root small f i hw
    | gate p e right => exact gate_root small f p e right hw
  obtain ⟨a,read,models⟩ := all
  exact ⟨a,read,List.all_eq_true.mpr (fun c hc => by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    exact models t ht)⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires
