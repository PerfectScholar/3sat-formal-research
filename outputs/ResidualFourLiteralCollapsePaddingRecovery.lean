import ResidualFourLiteralCollapsePaddingNative
import ResidualUniformAutarkyAttachment
import ResidualUniformAutarkyNative

namespace CanonicalResidual.FourLiteralCollapse.Padding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open DenseLinearPadding (home localName)
open UniformAutarky.Attachment (Paid step_append)

private theorem gadget_paid (f : CNF Nat) {v : Nat} {r : Row} (used : r ∈ gadget v) :
    Paid (f.relabel home) true r := by
  have checked : PaddingTable.table.all (fun q => q.any (fun l => decide (0 < l.1 ∧ l.1 < 9) && l.2)) = true := by
    decide +kernel
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked q hq)
  obtain ⟨range,sign⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨positive,within⟩ := of_decide_eq_true range
  refine ⟨(localName v l.1,l.2),List.mem_map_of_mem (f := Prod.map (localName v) id) hl,?_,sign⟩
  rw [CNF.vars_relabel]
  intro hit
  obtain ⟨w,_,eq⟩ := List.mem_map.mp hit
  unfold localName home at eq
  omega

theorem recover_pad (f : CNF Nat) : UniformAutarky.step (pad f) true = (UniformAutarky.step f true).relabel home := by
  apply step_append (by intro u v eq; unfold home at eq; omega)
  intro r hr
  obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hr
  exact gadget_paid f (v := v) inside

theorem pad_count (f : CNF Nat) : (pad f).length = f.length + 12 * f.numVars := by
  have constant (v : Nat) : (gadget v).length = 12 := by simp [gadget,CNF.relabel,PaddingTable.table]
  simp [pad,CNF.relabel,List.length_flatMap,constant,List.map_const',CNF.length_distinctVars,Nat.mul_comm]

theorem padding_removed (f : CNF Nat) :
    (UniformAutarky.step (pad f) true).length + 12 * f.numVars ≤ (pad f).length := by
  rw [recover_pad,pad_count]
  simpa [CNF.relabel] using Nat.add_le_add_right (UniformAutarky.step_sublist f true).length_le (12 * f.numVars)

theorem recovery_poly : ComputableInPolyTime (fun f : CNF Nat => UniformAutarky.step f true) encCNF encCNF :=
  UniformAutarky.step_poly true

end CanonicalResidual.FourLiteralCollapse.Padding
