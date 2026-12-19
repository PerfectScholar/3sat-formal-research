import ResidualHornBlock
import ResidualPolarityChange
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! Find a sign orientation for Horn propagation using a binary consistency formula. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation

open Cslib.Logic.PL Cslib.Complexity

def rowChecks (c : Clause Nat) : CNF Nat :=
  c.zipIdx.flatMap fun (l,i) => (c.drop (i+1)).map fun r => [l,r]

def checks (f : CNF Nat) : CNF Nat := f.flatMap rowChecks

def Renamable (f : CNF Nat) : Prop := ∃ m : Assignment, (PolarityChange.formula m f).IsHorn

theorem rowChecks_cons (l : Literal Nat) (rest : Clause Nat) :
    rowChecks (l::rest) = (rest.map fun r => [l,r]) ++ rowChecks rest := by
  rw [rowChecks,List.zipIdx_cons',List.flatMap_cons]
  simp only [Nat.zero_add,List.drop_succ_cons,List.drop_zero,List.flatMap_map]
  congr 1

private theorem negative_iff (m : Assignment) (l : Literal Nat) :
    l.eval m = true ↔ (PolarityChange.lit m l).2 = false := by
  obtain ⟨v,p⟩ := l
  cases p <;> cases h : m v <;> simp [PolarityChange.lit,SignedPropagationSubstitution.signedValue,h]

private theorem zero_positive (m : Assignment) (c : Clause Nat) :
    (∀ l ∈ c, l.eval m = true) ↔ ((PolarityChange.row m c).filter Prod.snd).length = 0 := by
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp only [PolarityChange.row,List.forall_mem_map,negative_iff,Bool.not_eq_true]

theorem rowChecks_exact (m : Assignment) (c : Clause Nat) :
    (rowChecks c).eval m = true ↔ (PolarityChange.row m c).IsHorn := by
  induction c with
  | nil => simp [rowChecks,PolarityChange.row,Clause.IsHorn]
  | cons l rest ih =>
    rw [rowChecks_cons,CNF.eval_append,Bool.and_eq_true,ih,CNF.eval_eq_true_iff,List.forall_mem_map]
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true]
    by_cases trueHere : l.eval m = true
    · have negative := (negative_iff m l).mp trueHere
      simp [trueHere,PolarityChange.row,Clause.IsHorn,negative]
    · have positive : (PolarityChange.lit m l).2 = true := by
        cases h : (PolarityChange.lit m l).2
        · exact (trueHere ((negative_iff m l).mpr h)).elim
        · rfl
      have pairs : (∀ r ∈ rest, l.eval m = true ∨ r.eval m = true) ↔
          ((PolarityChange.row m rest).filter Prod.snd).length = 0 := by
        simpa [trueHere] using zero_positive m rest
      change (∀ r ∈ rest, l.eval m = true ∨ r.eval m = true) ∧
        ((PolarityChange.row m rest).filter Prod.snd).length ≤ 1 ↔
        ((PolarityChange.lit m l :: PolarityChange.row m rest).filter Prod.snd).length ≤ 1
      rw [pairs]
      simp only [List.filter_cons,positive,ite_true,List.length_cons]
      omega

theorem checks_exact (m : Assignment) (f : CNF Nat) :
    (checks f).eval m = true ↔ (PolarityChange.formula m f).IsHorn := by
  simp only [checks,CNF.eval_eq_true_iff,CNF.IsHorn,PolarityChange.formula,List.forall_mem_flatMap,
    List.forall_mem_map]
  exact forall_congr' fun c => forall_congr' fun _ => by
    simpa only [CNF.eval_eq_true_iff] using rowChecks_exact m c

theorem checks_width (f : CNF Nat) : ∀ r ∈ checks f, r.length ≤ 2 := by
  intro r present
  obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp present
  obtain ⟨_,_,hs⟩ := List.mem_flatMap.mp hc
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
  exact le_rfl

theorem solve_checks (f : CNF Nat) : TwoSAT.solve (checks f) = true ↔ Renamable f := by
  rw [TwoSAT.solve_eq_true_iff,and_iff_right (checks_width f)]
  exact exists_congr fun m => checks_exact m f

def oriented (f : CNF Nat) : CNF Nat := PolarityChange.formula (TwoSAT.assignment (checks f)) f

theorem oriented_horn {f : CNF Nat} (hit : TwoSAT.solve (checks f) = true) : (oriented f).IsHorn := by
  have sat := ((TwoSAT.solve_eq_true_iff _).mp hit).2
  exact (checks_exact ..).mp (TwoSAT.eval_assignment_of_satisfiable (checks_width f) sat)

def decideHorn (f : CNF Nat) : Option Bool :=
  if TwoSAT.solve (checks f) then some (HornSAT.solve (oriented f)) else none

theorem decideHorn_spec (f : CNF Nat) (b : Bool) :
    decideHorn f = some b ↔ Renamable f ∧ (b = true ↔ f.Satisfiable) := by
  unfold decideHorn
  split
  · rename_i hit
    have horn := oriented_horn hit
    have val : HornSAT.solve (oriented f) = true ↔ f.Satisfiable := by
      rw [HornSAT.solve_eq_true_iff,and_iff_right horn]
      exact PolarityChange.formula_sat ..
    constructor
    · intro h
      exact ⟨(solve_checks f).mp hit,(Option.some.inj h ▸ val)⟩
    · rintro ⟨_,agree⟩
      exact congrArg some (Bool.eq_iff_iff.mpr (val.trans agree.symm))
  · rename_i miss
    constructor
    · intro impossible
      cases impossible
    · intro h
      exact (miss ((solve_checks f).mpr h.1)).elim

end CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation.checks_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation.decideHorn_spec
