import ResidualCyclicWindowCopyQuotient

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent adjacent_iff)
open SchedulePadding (Contact)

def row (flip b : Bool) (x : Nat) : Clause Nat := [(0,b),(1,b),(x,b != flip)]

def pair (flip : Bool) (x : Nat) : Formula := [row flip true x,row flip false x]

def sweep (flip : Bool) (k : Nat) : Formula := (List.range k).flatMap fun i => pair flip (i+2)

def family (k : Nat) : Formula := sweep false k ++ sweep true k

def input (k : Nat) : CopyQuery := presentCopies (family k)

theorem sweep_row {k : Nat} {flip : Bool} {c : Clause Nat} (hc : c ∈ sweep flip k) :
    ∃ i < k, ∃ b, c = row flip b (i+2) := by
  obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp hc
  rcases (show c = row flip true (i+2) ∨ c = row flip false (i+2) by simpa [pair] using used) with h | h
  · exact ⟨i,List.mem_range.mp hi,true,h⟩
  · exact ⟨i,List.mem_range.mp hi,false,h⟩

theorem row_mem_sweep {k i : Nat} (hi : i<k) (flip b : Bool) : row flip b (i+2) ∈ sweep flip k :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases b <;> simp [pair]⟩

theorem family_row {k : Nat} {c : Clause Nat} (hc : c ∈ family k) :
    ∃ i < k, ∃ flip b, c = row flip b (i+2) := by
  rcases List.mem_append.mp hc with l | r
  · obtain ⟨i,hi,b,rfl⟩ := sweep_row l
    exact ⟨i,hi,false,b,rfl⟩
  · obtain ⟨i,hi,b,rfl⟩ := sweep_row r
    exact ⟨i,hi,true,b,rfl⟩

theorem family_mem {k i : Nat} (hi : i<k) (flip b : Bool) : row flip b (i+2) ∈ family k := by
  cases flip
  · exact List.mem_append_left _ (row_mem_sweep hi false b)
  · exact List.mem_append_right _ (row_mem_sweep hi true b)

theorem model_sweep {a : Nat → Bool} (anchors : a 0 ≠ a 1) (flip : Bool) (k : Nat) :
    (sweep flip k).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,b,rfl⟩ := sweep_row hr
  cases a0 : a 0 <;> cases a1 : a 1 <;> cases b <;>
    simp_all [row,Clause.eval_cons,Literal.eval]

theorem model_family {a : Nat → Bool} (anchors : a 0 ≠ a 1) (k : Nat) : (family k).eval a = true := by
  simp [family,model_sweep anchors]

def assignment {k : Nat} (bits : Fin k → Bool) (v : Nat) : Bool :=
  if v = 1 then true else if h : 2 ≤ v ∧ v - 2 < k then bits ⟨v-2,h.2⟩ else false

theorem assignment_anchors {k : Nat} (bits : Fin k → Bool) : assignment bits 0 ≠ assignment bits 1 := by
  simp [assignment]

theorem assignment_free {k : Nat} (bits : Fin k → Bool) (i : Fin k) :
    assignment bits (i.val+2) = bits i := by
  have away : i.val+2 ≠ 1 := by omega
  simp only [assignment,away,ite_false,Nat.add_sub_cancel,Nat.le_add_left,i.isLt,and_self,dite_true]

theorem family_vars {k : Nat} (positive : 0<k) (z : Nat) :
    z ∈ (family k).vars ↔ z<k+2 := by
  constructor
  · intro hz
    obtain ⟨c,hc,bit,hl⟩ := CNF.mem_vars.mp hz
    obtain ⟨i,hi,flip,b,rfl⟩ := family_row hc
    simp [row] at hl
    rcases hl with h | h | h <;> omega
  · intro hz
    by_cases l : z=0
    · subst z
      exact CNF.mem_vars.mpr ⟨_,family_mem positive false true,true,by simp [row]⟩
    · by_cases r : z=1
      · subst z
        exact CNF.mem_vars.mpr ⟨_,family_mem positive false true,true,by simp [row]⟩
      · let i := z-2
        have hi : i<k := by omega
        have label : i+2=z := by omega
        exact CNF.mem_vars.mpr ⟨_,family_mem hi false true,true,by simp [row,label]⟩

theorem family_ternary (k : Nat) : ∀ c ∈ family k, c.length ≤ 3 := by
  intro c used
  obtain ⟨i,hi,flip,b,rfl⟩ := family_row used
  exact le_rfl

theorem input_yes (k : Nat) : input k ∈ cyclicWiredSAT := by
  refine ⟨copies_certificate (family_ternary k),(copies_exact _).2 ?_⟩
  exact ⟨assignment (k := k) (fun _ => false),model_family (assignment_anchors _) _⟩

theorem no_valid_order {k : Nat} (large : 6<k) (order : List Nat) :
    valid (wireQuotient (input k)) order = false := by
  let neighbors := (List.range k).map (·+2)
  have nd : neighbors.Nodup := List.nodup_range.map (fun _ _ eq => Nat.add_right_cancel eq)
  have count : neighbors.length = k := by simp [neighbors]
  apply copy_quotient_no_order_of_degree (f := family k) (u := 0) nd (by rwa [count]) _ order
  intro y seen
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp seen
  exact adjacent_iff.mpr ⟨by omega,_,family_mem (List.mem_range.mp hi) false true,
    ⟨true,by simp [row]⟩,⟨true,by simp [row]⟩⟩

#print axioms model_family
#print axioms family_vars
#print axioms input_yes
#print axioms no_valid_order

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors
