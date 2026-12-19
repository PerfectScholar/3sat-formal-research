import ResidualTwoPinChoiceCopies

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (recover recover_numberedCopy numberedCopy_size sameClauses sameClauses_eval
  sameClauses_of_same_rows)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000

def onAxis (c : Axis) (r : Clause Nat) : Bool :=
  r.all fun l => l.1 % 3 == c.val

def axisView (c : Axis) (g : CNF Nat) : CNF Nat :=
  CNF.relabel (fun n => n - c.val) (g.filter (onAxis c))

private theorem axis_slot (c : Axis) (k i : Nat) : slotName c k i % 3 = c.val := by
  have bound := c.isLt
  unfold slotName
  omega

private theorem axis_left (c : Axis) : c.val % 3 = c.val := Nat.mod_eq_of_lt c.isLt

private theorem tagged_axis (want found : Axis) {f : CNF Nat} {r : Clause Nat}
    (on : r ∈ numberedCopy found f) : onAxis want r = (found.val == want.val) := by
  obtain ⟨p,_,emitted⟩ := List.mem_flatMap.mp on
  simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at emitted
  rcases emitted with rfl | rfl | rfl <;>
    cases check : (found.val == want.val) <;>
    simp [onAxis,litName,axis_slot,axis_left,check]

private theorem filter_copy (want found : Axis) (f : CNF Nat) :
    (numberedCopy found f).filter (onAxis want) = if found = want then numberedCopy found f else [] := by
  by_cases yes : found = want
  · rw [ite_eq_left yes]
    apply List.filter_eq_self.mpr
    intro r inCopy
    rw [tagged_axis want found inCopy,yes,beq_self_eq_true]
  · rw [ite_eq_right yes]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r h
    have ⟨member,seen⟩ := List.mem_filter.mp h
    rw [tagged_axis want found member] at seen
    exact yes (Fin.ext (beq_iff_eq.mp seen))

private theorem filter_switches (want : Axis) :
    (switches.relabel visit).filter (onAxis want) = [] := by
  fin_cases want <;> decide +kernel

private theorem normalized_copy (c : Axis) (f : CNF Nat) :
    (numberedCopy c f).relabel (fun n => n - c.val) = numberedCopy 0 f := by
  unfold numberedCopy CNF.relabel
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  have atSlot (k i : Nat) : slotName c k i - c.val = slotName 0 k i := by simp [slotName]
  simp [emit,Clause.relabel,litName,atSlot]

theorem axisView_compile (c : Axis) (f : Sources) :
    axisView c (compile f) = numberedCopy 0 (source f c) := by
  unfold axisView compile
  simp only [List.filter_append,filter_switches,filter_copy,List.nil_append]
  have all : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide
  have n01 : (0 : Axis) ≠ 1 := by decide
  have n02 : (0 : Axis) ≠ 2 := by decide
  have n12 : (1 : Axis) ≠ 2 := by decide
  rcases all with rfl | rfl | rfl
  · simpa only [source,n01.symm,n02.symm,eq_self,ite_true,ite_false,List.append_nil] using
      normalized_copy 0 f.1
  · simpa only [source,n01,n01.symm,n12.symm,eq_self,ite_true,ite_false,List.nil_append,List.append_nil] using
      normalized_copy 1 f.2.1
  · simpa only [source,n02,n12,n02.symm,n12.symm,eq_self,ite_true,ite_false,List.nil_append] using
      normalized_copy 2 f.2.2

def recoverSources (g : CNF Nat) : Sources :=
  (recover (axisView 0 g),recover (axisView 1 g),recover (axisView 2 g))

theorem recoverSources_exact {f : Sources} {g : CNF Nat} (shape : shaped f)
    (perm : g.Perm (compile f)) : recoverSources g = f := by
  have read (c : Axis) : recover (axisView c g) = source f c := by
    have filtered : (axisView c g).Perm (axisView c (compile f)) :=
      (perm.filter (onAxis c)).map (Clause.relabel (fun n => n - c.val))
    rw [axisView_compile] at filtered
    apply recover_numberedCopy (shape c) (fun _ => filtered.mem_iff)
    rw [filtered.length_eq,numberedCopy_size]
    omega
  unfold recoverSources
  rw [read 0,read 1,read 2]
  rfl

def checks (f : Sources) : Bool :=
  EUThreeSAT.syntaxCheck f.1 && (EUThreeSAT.syntaxCheck f.2.1 && EUThreeSAT.syntaxCheck f.2.2)

theorem checks_exact (f : Sources) : checks f = true ↔ shaped f := by
  simp only [checks,Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff,source_shape_exact]

def verifies (p : CNF Nat × Sources) : Bool :=
  checks p.2 && sameClauses (p.1,compile p.2)

def decompose (g : CNF Nat) : Option Sources :=
  let src := recoverSources g
  if verifies (g,src) then some src else none

theorem decompose_reaches {f : Sources} {g : CNF Nat} (shape : shaped f)
    (perm : g.Perm (compile f)) : decompose g = some f := by
  have seen : verifies (g,f) = true := Bool.and_eq_true_iff.mpr
    ⟨(checks_exact f).mpr shape,sameClauses_of_same_rows (fun _ => perm.mem_iff)⟩
  simp only [decompose,recoverSources_exact shape perm,seen,ite_true]

theorem decompose_exact {f : Sources} {g : CNF Nat} (hit : decompose g = some f) :
    shaped f ∧ (g.Satisfiable ↔ f.1.Satisfiable ∨ f.2.1.Satisfiable ∨ f.2.2.Satisfiable) := by
  change (if verifies (g,recoverSources g) then some (recoverSources g) else none) = some f at hit
  split at hit
  · rename_i yes
    obtain rfl := Option.some.inj hit
    obtain ⟨shape,matchRows⟩ := Bool.and_eq_true_iff.mp yes
    have ready := (checks_exact _).mp shape
    exact ⟨ready,(exists_congr (sameClauses_eval matchRows)).trans (compile_sat_disjunction ready)⟩
  · contradiction

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies
