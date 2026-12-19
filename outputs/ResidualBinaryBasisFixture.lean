import ResidualJointPhaseHullPivot
import ResidualBinaryRepairLower

/-! A ternary input whose transitive consequences exceed the budget before basis extraction. -/
namespace CanonicalResidual.BinaryBasisFixture

open Cslib.Logic.PL
open JointPhaseCover (Phases covers)
open BinaryBasis (Binary)

private def link (u v : Nat) : Clause Nat := [(u,false),(v,true)]
def chain : CNF Nat := [link 2 3,link 3 4,link 4 5]
def fixture : CNF Nat :=
  (chain.map fun r => (0,true) :: r) ++ (chain.map fun r => (0,false) :: r) ++
    [[(1,true),(6,true)],[(1,false),(6,false)]]

def sample : PairProjection.Input := (fixture,(0,1))
private abbrev phases := JointPivot.pool sample
private abbrev raw := JointPhaseHull.hull phases
private abbrev basis := BinaryBasis.reduce raw
private def positive : CNF Nat := chain ++ [[(6,true)]]
private def negative : CNF Nat := chain ++ [[(6,false)]]

private theorem pool_shape : phases = [positive,negative,positive,negative] := by decide

private theorem wide_gate : SemanticJointPivot.allBinary phases = true := by decide

private theorem phase_width : ∀ f ∈ phases, Binary f := fun f hf r hr =>
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp wide_gate f hf) r hr)

private theorem pool_models (a : Nat → Bool) :
    (∃ f ∈ phases, f.eval a = true) ↔ chain.eval a = true := by
  rw [pool_shape]
  have left : positive.eval a = true ↔ chain.eval a = true ∧ a 6 = true := by
    simp [positive,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
      Clause.eval_nil,Literal.eval,Bool.and_eq_true]
  have right : negative.eval a = true ↔ chain.eval a = true ∧ a 6 = false := by
    simp [negative,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
      Clause.eval_nil,Literal.eval,Bool.and_eq_true]
  constructor
  · rintro ⟨f,hf,valid⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (left.mp valid).1
    · exact (right.mp valid).1
    · exact (left.mp valid).1
    · exact (right.mp valid).1
  · intro h
    cases bit : a 6
    · exact ⟨negative,by simp,right.mpr ⟨h,bit⟩⟩
    · exact ⟨positive,by simp,left.mpr ⟨h,bit⟩⟩

private theorem chain_width : Binary chain := by
  intro r hr
  simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

private theorem link_model (a : Nat → Bool) (u v : Nat) :
    (link u v).eval a = true ↔ a u = false ∨ a v = true := by
  simp [link,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private def threshold (i v : Nat) : Bool := decide (i ≤ v)

private theorem threshold_model (i : Nat) : chain.eval (threshold i) = true := by
  have follows (u : Nat) : (link u (u+1)).eval (threshold i) = true := by
    rw [link_model]
    by_cases h : i ≤ u
    · exact Or.inr (decide_eq_true (by omega))
    · exact Or.inl (decide_eq_false h)
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => by
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact follows 2
    · exact follows 3
    · exact follows 4

private def broken (i v : Nat) : Bool :=
  if v = i then true else if v = i+1 then false else threshold (i+2) v

private theorem broken_at (i : Nat) : broken i i = true ∧ broken i (i+1) = false := by
  simp [broken]

private theorem repaired_left (i v : Nat) (apart : v ≠ i) :
    threshold (i+2) v = broken i v := by
  by_cases last : v = i+1
  · simp [broken,last,threshold]
  · simp [broken,apart,last]

private theorem repaired_right (i v : Nat) (apart : v ≠ i+1) :
    threshold i v = broken i v := by
  by_cases early : v = i
  · simp [threshold,broken,early]
  · have same : i ≤ v ↔ i+2 ≤ v := by omega
    simp [broken,early,apart,threshold,same]

private theorem required_row {g : CNF Nat} (wide : Binary g)
    (models : ∀ a : Nat → Bool, g.eval a = chain.eval a)
    (i : Nat) (uses : link i (i+1) ∈ chain) :
    ∃ r ∈ g, r = link i (i+1) ∨ r = (link i (i+1)).reverse := by
  have bits := broken_at i
  have badChain : chain.eval (broken i) = false := Bool.eq_false_iff.mpr fun yes => by
    have row := (link_model (broken i) i (i+1)).mp ((CNF.eval_eq_true_iff ..).mp yes _ uses)
    simp [bits.1,bits.2] at row
  obtain ⟨r,hr,shape⟩ := BinaryBasis.repairs_force_clause wide (by omega : i ≠ i+1)
    ((models _).trans badChain) ((models _).trans (threshold_model (i+2)))
    ((models _).trans (threshold_model i)) (repaired_left i) (repaired_right i)
  exact ⟨r,hr,by simpa [link,bits.1,bits.2] using shape⟩

private theorem required_rows {g : CNF Nat} (wide : Binary g)
    (models : ∀ a : Nat → Bool, g.eval a = chain.eval a) :
    ∃ rs : CNF Nat, rs.length = 3 ∧ rs.Nodup ∧ rs ⊆ g ∧
      ∀ a : Nat → Bool, rs.eval a = chain.eval a := by
  obtain ⟨p,hp,sp⟩ := required_row wide models 2 (by decide)
  obtain ⟨q,hq,sq⟩ := required_row wide models 3 (by decide)
  obtain ⟨r,hr,sr⟩ := required_row wide models 4 (by decide)
  refine ⟨[p,q,r],rfl,?_,?_,?_⟩
  · rcases sp with rfl | rfl <;> rcases sq with rfl | rfl <;> rcases sr with rfl | rfl <;> decide
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  · intro a
    have order {c d : Clause Nat} (shape : c = d ∨ c = d.reverse) : c.eval a = d.eval a := by
      rcases shape with rfl | rfl
      · rfl
      · apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff,List.mem_reverse]
    simp only [chain,CNF.eval_cons,order sp,order sq,order sr]

theorem chain_lower_bound {g : CNF Nat} (wide : Binary g) (models : ∀ a : Nat → Bool,
    g.eval a = chain.eval a) : 3 ≤ g.length := by
  obtain ⟨rs,len,unique,inside,_⟩ := required_rows wide models
  exact len ▸ (unique.subperm inside).length_le

private theorem unit_hull_empty : JointPhaseHull.units phases = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r candidate
  have force (ok : JointPhaseHull.common phases r = true) (i : Nat) :
      r.eval (threshold i) = true := by
    obtain ⟨f,hf,model⟩ := (pool_models _).mpr (threshold_model i)
    exact (JointPhaseHull.common_spec phase_width r).mp ok f hf _ model
  intro ok
  simp only [JointPhaseHull.unaryRows,List.mem_cons,List.mem_map] at candidate
  rcases candidate with rfl | ⟨⟨v,s⟩,_,rfl⟩
  · exact Bool.false_ne_true (force ok 0)
  · cases s
    · have high := force ok 0
      simp [threshold,Clause.eval_cons,Clause.eval_nil,Literal.eval] at high
    · have low := force ok (v+1)
      simp [threshold,Clause.eval_cons,Clause.eval_nil,Literal.eval] at low

private theorem checked_raw : JointPhaseHull.checked phases = some raw := by
  have small : phases.length ≤ 4 := by decide
  have covered : covers (raw,phases) = true := (JointPhaseCover.covers_spec _ _ small
    JointPhaseHull.hull_binary).mpr fun a yes =>
      (pool_models a).mpr (JointPhaseHull.hull_entails phase_width chain_width
        (fun f hf b model => (pool_models b).mp ⟨f,hf,model⟩) yes)
  have unitsReject : covers (JointPhaseHull.units phases,phases) ≠ true := by
    intro yes
    have model : (JointPhaseHull.units phases).eval (broken 2) = true := by rw [unit_hull_empty]; rfl
    have bad := (pool_models _).mp (JointPhaseCover.covers_sound (p := (_,phases)) yes _ model)
    have row := (link_model (broken 2) 2 3).mp ((CNF.eval_eq_true_iff ..).mp bad _ (by decide))
    have bits := broken_at 2
    simp [bits.1,bits.2] at row
  simp [JointPhaseHull.checked,wide_gate,unitsReject,covered]

private def rawLinks : CNF Nat :=
  [link 2 3,(link 2 3).reverse,link 2 4,(link 2 4).reverse,link 2 5,(link 2 5).reverse,
   link 3 4,(link 3 4).reverse,link 3 5,(link 3 5).reverse,link 4 5,(link 4 5).reverse]

private theorem chain_entails_links (a : Nat → Bool) : chain.eval a = true → rawLinks.eval a = true := by
  simp only [chain,rawLinks,link,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    Bool.or_false,Bool.and_true,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true]
  cases a 2 <;> cases a 3 <;> cases a 4 <;> cases a 5 <;> decide

theorem hull_at_least_twelve : 12 ≤ raw.length := by
  let candidates := JointPhaseHull.unaryRows (JointPhaseHull.vocabulary phases) ++
    JointPhaseHull.pairedRows (JointPhaseHull.vocabulary phases)
  have contains : rawLinks.all (fun r => candidates.contains r) = true := by decide
  have included : rawLinks ⊆ raw := by
    intro r hr
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · change r ∈ candidates
      simpa using List.all_eq_true.mp contains r hr
    · exact (JointPhaseHull.common_spec phase_width r).mpr fun f hf a yes =>
        (CNF.eval_eq_true_iff ..).mp (chain_entails_links a ((pool_models a).mp ⟨f,hf,yes⟩)) r hr
  have noDup : rawLinks.Nodup := by decide
  exact (noDup.subperm included).length_le

theorem chain_irredundant_size {g : CNF Nat} (wide : Binary g)
    (models : ∀ a : Nat → Bool, g.eval a = chain.eval a) (unique : g.Nodup)
    (witness : ∀ r ∈ g, ∃ a : Nat → Bool, (BinaryBasis.without g r).eval a = true ∧ r.eval a = false) :
    g.length = 3 := by
  obtain ⟨rs,len,_,base,equivalent⟩ := required_rows wide models
  have subset : g ⊆ rs := by
    intro r hr
    by_contra notIn
    obtain ⟨a,others,except⟩ := witness r hr
    have kept : rs.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun q hq =>
      (CNF.eval_eq_true_iff ..).mp others q
        (BinaryBasis.mem_without.mpr ⟨base hq,fun eq => notIn (eq ▸ hq)⟩)
    have ok : g.eval a = true := (models a).trans ((equivalent a).symm.trans kept)
    exact Bool.false_ne_true (except.symm.trans ((CNF.eval_eq_true_iff ..).mp ok r hr))
  have upper : g.length ≤ 3 := (unique.subperm subset).length_le.trans_eq len
  exact Nat.le_antisymm upper (chain_lower_bound wide models)

theorem basis_has_three : basis.length = 3 := by
  have wide : Binary basis := fun r hr =>
    JointPhaseHull.hull_binary r ((BinaryBasis.reduce_sublist raw).subset hr)
  have models (a : Nat → Bool) : basis.eval a = chain.eval a := Bool.eq_iff_iff.mpr (by
    rw [BinaryBasis.reduce_eval _ JointPhaseHull.hull_binary]
    exact (JointPhaseHull.checked_exact checked_raw a).trans (pool_models a))
  exact chain_irredundant_size wide models (BinaryBasis.reduce_nodup raw)
    (fun _ hr => BinaryBasis.reduce_witness raw JointPhaseHull.hull_binary hr)

private theorem phase_class {f : CNF Nat} (hf : f ∈ phases) : f = positive ∨ f = negative := by
  simpa [pool_shape,or_comm,or_left_comm,or_assoc] using hf

private theorem positive_required (chosen : Phases) (inside : chosen ⊆ phases)
    (preserves : ∀ a : Nat → Bool, (∃ f ∈ chosen, f.eval a = true) ↔ ∃ f ∈ phases, f.eval a = true) :
    positive ∈ chosen := by
  let a : Nat → Bool := fun v => v == 6
  have sat : positive.eval a = true := by decide
  have misses : negative.eval a = false := by decide
  have present : positive ∈ phases := by rw [pool_shape]; simp
  obtain ⟨f,hf,yes⟩ := (preserves a).mpr ⟨positive,present,sat⟩
  rcases phase_class (inside hf) with rfl | rfl
  · exact hf
  · exact False.elim (Bool.false_ne_true (misses.symm.trans yes))

private theorem negative_required (chosen : Phases) (inside : chosen ⊆ phases)
    (preserves : ∀ a : Nat → Bool, (∃ f ∈ chosen, f.eval a = true) ↔ ∃ f ∈ phases, f.eval a = true) :
    negative ∈ chosen := by
  let a : Nat → Bool := fun _ => false
  have sat : negative.eval a = true := by decide
  have misses : positive.eval a = false := by decide
  have present : negative ∈ phases := by rw [pool_shape]; simp
  obtain ⟨f,hf,yes⟩ := (preserves a).mpr ⟨negative,present,sat⟩
  rcases phase_class (inside hf) with rfl | rfl
  · exact False.elim (Bool.false_ne_true (misses.symm.trans yes))
  · exact hf

private theorem phase_product_lower (chosen : Phases) (inside : chosen ⊆ phases)
    (preserves : ∀ a : Nat → Bool, (∃ f ∈ chosen, f.eval a = true) ↔ ∃ f ∈ phases, f.eval a = true) :
    16 ≤ SemanticJointPivot.phaseProduct chosen := by
  have distinct : positive ≠ negative := by decide
  have two : ([positive,negative] : Phases).Nodup := by simp [distinct]
  have members : ([positive,negative] : Phases) ⊆ chosen := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact positive_required chosen inside preserves
    · exact negative_required chosen inside preserves
  have size : 2 ≤ chosen.length := (two.subperm members).length_le
  have each : ∀ f ∈ chosen, f.length = 4 := by
    intro f hf
    rcases phase_class (inside hf) with rfl | rfl <;> rfl
  clear inside preserves members
  rcases chosen with _ | ⟨f,_ | ⟨g,rest⟩⟩
  · simp at size
  · simp at size
  · have first := each f (by simp)
    have second := each g (by simp)
    rcases rest with _ | ⟨h,_ | ⟨k,tail⟩⟩
    · simp [SemanticJointPivot.phaseProduct,JointPivot.slot,first,second]
    · have third := each h (by simp)
      simp [SemanticJointPivot.phaseProduct,JointPivot.slot,first,second,third]
    · have third := each h (by simp)
      have fourth := each k (by simp)
      simp [SemanticJointPivot.phaseProduct,JointPivot.slot,first,second,third,fourth]

theorem phase_selection_at_least_sixteen : 16 ≤ JointPhaseSelection.cost sample :=
  phase_product_lower _ (JointPhaseSelection.select_sublist sample).subset (JointPhaseSelection.select_eval sample)

private theorem cost_of_fitting_basis (p : PairProjection.Input) {f : CNF Nat}
    (found : JointPhaseHull.checked (JointPivot.pool p) = some f)
    (fits : (BinaryBasis.reduce f).length ≤ JointPhaseSelection.cost p) :
    JointPhaseHullPivot.cost p = (BinaryBasis.reduce f).length := by
  simp only [JointPhaseHullPivot.cost,JointPhaseHullPivot.choice,found,Option.elim_some,ite_eq_left fits]

private theorem output_of_fitting_basis (p : PairProjection.Input) {f : CNF Nat} {n : Nat}
    (found : JointPhaseHull.checked (JointPivot.pool p) = some f)
    (size : (BinaryBasis.reduce f).length = n)
    (fits : n ≤ JointPhaseSelection.cost p)
    (within : n ≤ (PairProjection.localRows p).length) (outside : PairProjection.outsideRows p = []) :
    JointPhaseHullPivot.eligible p = true ∧ (JointPhaseHullPivot.output p).length = n := by
  have cost : JointPhaseHullPivot.cost p = n :=
    (cost_of_fitting_basis p found (size.le.trans fits)).trans size
  have budget : JointPhaseHullPivot.cost p ≤ (PairProjection.localRows p).length :=
    cost.le.trans within
  have count := JointPhaseHullPivot.output_length p
  exact ⟨decide_eq_true budget,by simpa only [cost,outside,List.length_nil,Nat.zero_add] using count⟩

attribute [local irreducible] JointPhaseSelection.cost JointPhaseHull.checked
  JointPhaseHull.hull BinaryBasis.reduce JointPhaseHullPivot.cost JointPhaseHullPivot.output

private theorem local_eight : (PairProjection.localRows sample).length = 8 := by decide
private theorem no_outside : PairProjection.outsideRows sample = [] := by decide

private theorem three_fits_local : 3 ≤ (PairProjection.localRows sample).length :=
  Nat.le_trans (by decide : 3 ≤ 8) (Nat.le_of_eq local_eight.symm)

set_option maxHeartbeats 60000 in
theorem compact_pair_advances : (PairProjection.localRows sample).length = 8 ∧
    12 ≤ raw.length ∧ 16 ≤ JointPhaseSelection.cost sample ∧
    JointPhaseHullPivot.eligible sample = true ∧ (JointPhaseHullPivot.output sample).length = 3 :=
  ⟨local_eight,hull_at_least_twelve,phase_selection_at_least_sixteen,
    output_of_fitting_basis sample (f := raw) (n := 3) checked_raw basis_has_three
      (Nat.le_trans (by decide : 3 ≤ 16) phase_selection_at_least_sixteen) three_fits_local no_outside⟩

end CanonicalResidual.BinaryBasisFixture

#print axioms CanonicalResidual.BinaryBasisFixture.chain_lower_bound
#print axioms CanonicalResidual.BinaryBasisFixture.compact_pair_advances
