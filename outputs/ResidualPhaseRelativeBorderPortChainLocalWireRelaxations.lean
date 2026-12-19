import ResidualPhaseRelativeBorderPortChainLocalWireSupport
import ResidualPhaseRelativeBorderPortChainLocalWireShape

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

private def taut (v : Nat) : CNF Nat := [[(v,true),(v,false)],[(v,false),(v,true)]]

set_option maxHeartbeats 1100000 in
private theorem or_shadow_code (out lo hi : Nat) :
    ProjectedPins.localShadow (orTable out lo hi) =
      taut out ++ [[(out,true),(lo,false)],[(out,true),(hi,false)],[(lo,false),(out,true)]] ++
      taut lo ++ [[(hi,false),(out,true)]] ++ taut hi := rfl

private theorem or_shadow_model (a : Nat → Bool) (out lo hi : Nat)
    (low : a lo=true → a out=true) (high : a hi=true → a out=true) :
    (ProjectedPins.localShadow (orTable out lo hi)).eval a=true := by
  rw [or_shadow_code]
  cases hx : a out <;> cases hy : a lo <;> cases hz : a hi <;>
    simp_all [taut,CNF.eval_cons,Clause.eval_cons]

set_option maxHeartbeats 1300000 in
private theorem or_affine (out lo hi : Nat) :
    AffineFrame.block (orTable out lo hi)=[⟨[],false⟩] := rfl

private theorem clause_omits (k : Nat) (f : CNF Nat) (i : Nat) :
    BlindTriples.IsOmission (tableAt k f (.clause i)) :=
  ⟨_,_,rfl,(clause_aligned k f i).unique,rfl,rfl⟩

private theorem shadow_model {k : Nat} {f : CNF Nat} {a : Nat → Bool}
    (pass : ∀ p e (right child : Bool), a (helper p e child)=true →
      a (node f p (e+(if right then 1 else 0)))=true) :
    (ProjectedPins.shadow (encode k f)).eval a=true := by
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
  cases s with
  | clause j =>
    have yes := BlindTriples.full_binary_models (f := [tableAt k f (.clause j)])
      (by intro t used; obtain rfl := List.mem_singleton.mp used; exact clause_omits k f j) a
    simpa only [ProjectedPins.shadow,List.flatMap_cons,List.flatMap_nil,List.append_nil] using yes
  | gate p e right =>
    exact or_shadow_model a _ _ _ (pass p e right false) (pass p e right true)

theorem all_affine (k : Nat) (f : CNF Nat) (a : Nat → Bool) : (AffineFrame.board (encode k f)).Holds a := by
  intro eq used
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp used
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
  cases s with
  | clause i =>
    apply BlindTriples.full_affine_models (f := [tableAt k f (.clause i)]) (a := a)
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact clause_omits k f i
    · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,h⟩
  | gate p e right =>
    rw [show AffineFrame.block (tableAt k f (.gate p e right))=[⟨[],false⟩] from or_affine ..] at h
    obtain rfl := List.mem_singleton.mp h
    rfl

private theorem helper_not_clause (k : Nat) (f : CNF Nat) (i p e : Nat) (h : Bool) :
    helper p e h∉(tableAt k f (.clause i)).scope := by
  rw [clause_scope]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  unfold helper point
  cases h <;> simp <;> omega

private theorem clause_read (k : Nat) (f : CNF Nat) (i : Nat) {w : List Bool}
    (width : w.length=3) :
    ∃ a : Nat → Bool, (tableAt k f (.clause i)).scope.map a=w ∧
      (ProjectedPins.shadow (encode k f)).eval a=true := by
  let c := tableAt k f (.clause i)
  let a := SAT.assignment (nameFormula c.scope) w
  have same : w.length=c.scope.length := width
  have bots (p e : Nat) (h : Bool) : a (helper p e h)=false := by
    simp only [a,SAT.assignment,nameFormula_vars]
    have loc : c.scope.idxOf (helper p e h)=c.scope.length :=
      List.idxOf_eq_length (helper_not_clause k f i p e h)
    rw [loc,← same]
    simp [List.getD_eq_getElem?_getD]
  exact ⟨a,BlindTriples.read_word (clause_aligned k f i).unique same,
    shadow_model (fun p e _ child yes => by simp [bots p e child] at yes)⟩

theorem each_row_extends_shadow (k : Nat) (f : CNF Nat) {c : Constraint Table Nat} (used : c∈encode k f)
    {w : List Bool} (row : w∈c.rel.rows) :
    ∃ a : Nat → Bool, c.scope.map a=w ∧ (ProjectedPins.shadow (encode k f)).eval a=true := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
  cases s with
  | clause i => exact clause_read k f i (Table.wellFormed_eq_true.mp (clause_aligned k f i).formed _ row)
  | gate p e right =>
    obtain ⟨b,x,y,rfl,yes⟩ := or_row row
    let state : Values := ⟨fun _ => b,fun _ _ => b,fun _ _ h => if h then y else x⟩
    have constant (q j : Nat) : state.assignment (node f q j)=b := by
      unfold node
      split <;> simp only [assignment_hub,assignment_point,state]
    have read : (tableAt k f (.gate p e right)).scope.map state.assignment=[b,x,y] := by
      change [state.assignment (node f p _),state.assignment (helper p e false),
        state.assignment (helper p e true)]=_
      simp [constant,state]
    refine ⟨state.assignment,read,shadow_model (fun q j dir h live => ?_)⟩
    rw [constant]
    cases h
    · have hx : x=true := by simpa [state] using live
      simp [yes,hx]
    · have hy : y=true := by simpa [state] using live
      simp [yes,hy]

private theorem pin_map {ns : List Nat} {a : Nat → Bool} {w : List Bool} (read : ns.map a=w) :
    ∀ l∈ns.zip w, a l.1=l.2 := by
  have pairs (names : List Nat) : names.zip (names.map a)=names.map (fun v => (v,a v)) := by
    induction names with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [← read,pairs]
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rfl

private theorem stable_filter {f : Tables} {p : Constraint Table Nat → List Bool → Bool}
    (safe : ∀ c∈f, ∀ w∈c.rel.rows, p c w=true) :
    f.map (fun c => (⟨⟨c.rel.arity,c.rel.rows.filter (p c)⟩,c.scope⟩ : Constraint Table Nat))=f := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro c hc
  rw [List.filter_eq_self.mpr (safe c hc)]
  cases c with
  | mk rel names => cases rel; rfl

theorem encode_mixed_fixed (k : Nat) (f : CNF Nat) :
    MixedClosure.byBinary (encode k f)=encode k f ∧ MixedClosure.byAffine (encode k f)=encode k f := by
  constructor
  · apply stable_filter
    intro c hc w hw
    obtain ⟨a,read,model⟩ := each_row_extends_shadow k f hc hw
    exact (ProjectedPins.viable_exact (ProjectedPins.shadow_binary _) _).mpr ⟨a,model,pin_map read⟩
  · apply stable_filter
    intro c hc w hw
    obtain ⟨a,read,_⟩ := each_row_extends_shadow k f hc hw
    exact (AffineFrame.viable_exact _ _).mpr ⟨a,all_affine k f a,pin_map read⟩

theorem joint_implies_pairwise {k : Nat} {f : Tables} (positive : 1≤k) (support : JointSupport k f) :
    Overlap.refine f=f := by
  apply stable_filter
  intro c hc w hw
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨a,read,ok⟩ := support c hc w hw [d] (by simpa using hd) positive
  rw [← read]
  exact Overlap.supported_model (List.all_eq_true.mp ok d List.mem_cons_self) c

theorem encode_reduced_fixed {k : Nat} (positive : 1≤k) (f : CNF Nat) :
    OverlapSubsumption.reduced (encode k f)=encode k f := by
  have pair := joint_implies_pairwise positive (encode_jointSupport k f)
  have subset := OverlapSubsumption.overlap_le_scope (fun c hc => (encode_shape k f c hc).1)
  rw [pair] at subset
  have shrink := ScopeConjunction.refine_below (encode k f)
  have scope : ScopeConjunction.refineTables (encode k f)=encode k f := MixedClosure.eq_of_same_volume shrink
    (Nat.le_antisymm (MixedClosure.volume_le shrink) (MixedClosure.volume_le subset))
  have mixed := (MixedClosure.step_fixed_iff _).mpr (encode_mixed_fixed k f)
  have step : OverlapSubsumption.round ScopeConjunction.refineTables (encode k f)=encode k f := by
    rw [OverlapSubsumption.round,mixed,scope]
  exact Function.iterate_fixed step _

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires
