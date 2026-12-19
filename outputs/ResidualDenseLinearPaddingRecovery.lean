import ResidualDenseLinearPaddingNative
import ResidualUniformAutarkyRecoveryNative
import ResidualContextualBinaryPackingRecovery

namespace CanonicalResidual.DenseLinearPadding

open Cslib.Logic.PL
open UniformAutarky.Attachment (Paid step_append step_rows)
open SemanticSupport.ParityCatalog (RowsInto)

private theorem home_injective : Function.Injective home := by
  intro u v same
  unfold home at same
  omega

private theorem gadget_paid (f : CNF Nat) {v : Nat} {r : Clause Nat} (hr : r ∈ gadget v) :
    Paid (f.relabel home) true r := by
  have checked : table.all (fun q => q.any (fun l => decide (0 < l.1 ∧ l.1 < 9) && l.2)) = true := by
    decide +kernel
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked q hq)
  obtain ⟨range,sign⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨positive,within⟩ := of_decide_eq_true range
  refine ⟨(localName v l.1,l.2),List.mem_map_of_mem (f := Prod.map (localName v) id) hl,?_,sign⟩
  rw [CNF.vars_relabel]
  intro hit
  obtain ⟨w,_,eq⟩ := List.mem_map.mp hit
  unfold localName home at eq
  omega

theorem step_pad (f : CNF Nat) :
    UniformAutarky.step (pad f) true = (UniformAutarky.step f true).relabel home := by
  apply step_append home_injective
  intro r hr
  obtain ⟨v,_,used⟩ := List.mem_flatMap.mp hr
  exact gadget_paid f (v := v) used

private theorem relabel_rows {f : CNF Nat} (name rename : Nat → Nat) :
    (f.relabel name).relabel rename = f.relabel (rename ∘ name) := by
  simp [CNF.relabel,Clause.relabel,List.map_map,Function.comp_def,Prod.map]

private theorem relabel_paid {f : CNF Nat} {r : Clause Nat} {b : Bool} {rename : Nat → Nat}
    (inj : Function.Injective rename) (safe : Paid f b r) : Paid (f.relabel rename) b (r.relabel rename) := by
  obtain ⟨l,hl,off,sign⟩ := safe
  refine ⟨(rename l.1,l.2),List.mem_map_of_mem (f := Prod.map rename id) hl,?_,sign⟩
  rw [CNF.vars_relabel]
  intro hit
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp hit
  exact off (inj eq ▸ hw)

theorem step_pad_renamed {f g : CNF Nat} {rename : Nat → Nat}
    (inj : Function.Injective rename) (incoming : RowsInto ((pad f).relabel rename) g)
    (outgoing : RowsInto g ((pad f).relabel rename)) :
    RowsInto (UniformAutarky.step g true) ((UniformAutarky.step f true).relabel (rename ∘ home)) ∧
      RowsInto ((UniformAutarky.step f true).relabel (rename ∘ home)) (UniformAutarky.step g true) := by
  apply step_rows (inj.comp home_injective)
  · intro r hr
    rw [← relabel_rows] at hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact incoming _ (List.mem_map_of_mem (List.mem_append_left _ hs))
  · intro r hr
    obtain ⟨s,hs,perm⟩ := outgoing r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    rcases List.mem_append.mp hq with core | extras
    · obtain ⟨source,used,rfl⟩ := List.mem_map.mp core
      have equal := relabel_rows (f := [source]) home rename
      change [(source.relabel home).relabel rename] = [source.relabel (rename ∘ home)] at equal
      exact .inl ⟨source,used,(List.singleton_inj.mp equal) ▸ perm⟩
    · obtain ⟨v,_,used⟩ := List.mem_flatMap.mp extras
      obtain ⟨l,hl,off,sign⟩ := relabel_paid inj (gadget_paid f (v := v) used)
      exact .inr ⟨l,perm.mem_iff.mpr hl,by rwa [← relabel_rows],sign⟩

theorem cycle_and_plane (f : CNF Nat) :
    UniformAutarky.step (ContextualBinaryPivot.Padding.attach f) false =
      (UniformAutarky.step f false).relabel ContextualBinaryPivot.Padding.center ∧
    UniformAutarky.step (pad f) true = (UniformAutarky.step f true).relabel home :=
  ⟨ContextualBinaryPivot.Padding.uniform_false_commutes f,step_pad f⟩

theorem pad_clause_count (f : CNF Nat) : (pad f).length = f.length + 12 * f.numVars := by
  have blockSize (v : Nat) : (gadget v).length = 12 := by
    simp [gadget,CNF.relabel,table]
  have size : (f.distinctVars.flatMap gadget).length = 12 * f.numVars := by
    simp [List.length_flatMap,blockSize,List.map_const',CNF.length_distinctVars,Nat.mul_comm]
  simp [pad,CNF.relabel,size]

theorem padding_removed_count (f : CNF Nat) :
    (UniformAutarky.step (pad f) true).length + 12 * f.numVars ≤ (pad f).length := by
  rw [step_pad,pad_clause_count]
  simpa [CNF.relabel] using Nat.add_le_add_right (UniformAutarky.step_sublist f true).length_le (12 * f.numVars)

namespace Examples

def clause : CNF Nat := [[(0,false),(1,false),(2,false)]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 18000 in
theorem padded_pair_declines :
    PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.run (pad clause) = none := by
  decide +kernel

theorem padded_hall_declines : CNFPinHall.run (pad clause) = none := by
  have linear : HornPair.LinearThree clause := by
    constructor
    · intro r used
      obtain rfl := List.mem_singleton.mp used
      decide +kernel
    · intro r hr q hq ne
      exact (ne ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hq).symm)).elim
  let p : Fixed := ⟨pad clause,pad_linear linear,pad_dense _,pad_both_signs _⟩
  have populated : pad clause ≠ [] := by decide +kernel
  exact (hall_run_eq_pair p populated).trans padded_pair_declines

theorem padded_reduces :
    UniformAutarky.step (pad clause) true = clause.relabel home := by
  rw [step_pad]
  have fixed : UniformAutarky.step clause true = clause := by decide +kernel
  rw [fixed]

theorem padded_size :
    (pad clause).length = 37 ∧ (UniformAutarky.step (pad clause) true).length = 1 := by
  rw [pad_clause_count,padded_reduces]
  decide +kernel

theorem padded_accepted : UniformAutarky.runPositive (pad clause) = some true := by
  have accepts : CNFPinHall.run (clause.relabel home) = some true := by decide +kernel
  simp [UniformAutarky.runPositive,padded_reduces,accepts]

theorem model_replayed :
    (pad clause).eval (UniformAutarky.read (UniformAutarky.restore true (pad clause,[]))) = true := by
  have restored := UniformAutarky.restore_eval true (pad clause,[])
  rw [restored]
  change (UniformAutarky.step (pad clause) true).eval (UniformAutarky.read []) = true
  rw [padded_reduces]
  decide +kernel

end Examples

end CanonicalResidual.DenseLinearPadding
