import AffineConditionalSyndromeSharedChoiceNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice

open Cslib.Logic.PL CanonicalResidual.WideAuxiliary

def positiveInput : CNF Nat := [[(0,true)]]

def counterAssignment (i : Nat) : Bool := i == 0 || i == 1

theorem actual_counter :
    (independent (challenge positiveInput)).eval counterAssignment = true ∧
    (panel (challenge positiveInput) false).eval counterAssignment = false ∧
    (panel (challenge positiveInput) true).eval counterAssignment = false := by
  decide +kernel

theorem live_but_unsafe :
    ¬ Safe (challenge positiveInput) ∧
      (independent (challenge positiveInput)).Satisfiable ∧
      ∀ b, (panel (challenge positiveInput) b).Satisfiable := by
  refine ⟨?_,challenge_baseline_live _,challenge_both_live _⟩
  intro certified
  obtain ⟨b,found⟩ := (certified counterAssignment).mp actual_counter.1
  cases b
  · rw [actual_counter.2.1] at found
    cases found
  · rw [actual_counter.2.2] at found
    cases found

def oppositeUnits : CNF Nat := [[(0,true)],[(0,false)]]

theorem safe_without_common :
    Safe (challenge oppositeUnits) ∧ tryCommon (challenge oppositeUnits) = none := by
  refine ⟨?_,by decide +kernel⟩
  by_contra no
  obtain ⟨a,yes⟩ := (sharing_unsafe_iff_sat _).mp no
  simp [oppositeUnits,CNF.eval_cons,Clause.eval_cons,Literal.eval] at yes

def sharedPart : Clause Nat := [(0,true),(1,true)]

def privateParts (n : Nat) : CNF Nat :=
  (List.range n).map (fun i => [(2*i+2,true),(2*i+3,false)])

theorem common_batch (n : Nat) (nonempty : 0 < n) :
    ∃ x f, tryCommon (common sharedPart (privateParts n)) = some (x,f) ∧
      (∀ r ∈ f, r.length ≤ 3) ∧ f.length = n+1 ∧
      ∀ a, ExtendsBy f {x} a ↔ (independent (common sharedPart (privateParts n))).eval a = true := by
  let gs := common sharedPart (privateParts n)
  have length : (privateParts n).length = n := by simp [privateParts]
  have small : ∀ r ∈ privateParts n, r.length ≤ 2 := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp
  have head : sharedHead gs = sharedPart := by
    cases hr : privateParts n with
    | nil => rw [hr,List.length_nil] at length; omega
    | cons r rs => simp [gs,common,hr,sharedHead]
  have passes : commonTest gs = true := by
    simp only [commonTest,head,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,beq_iff_eq]
    refine ⟨by decide,fun g hg => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    exact ⟨rfl,small r hr⟩
  let x := commonName gs
  let f := commonEncode x (sharedHead gs) (panel gs true)
  have out : tryCommon gs = some (x,f) := by simp [tryCommon,passes,x,f]
  obtain ⟨width,size⟩ := tryCommon_width_size out
  have groupsLen : gs.length = n := by simp only [gs,common,List.length_map,length]
  exact ⟨x,f,out,width,by simpa only [groupsLen] using size,tryCommon_preserves out⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice
