import ResidualColourNeighbourhoodBoundaryNAEThreeBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary

open Cslib.Logic.PL

set_option maxRecDepth 21000
set_option maxHeartbeats 50000000

def ternaryRow : Row := [(0,true),(1,true),(2,true)]

theorem boundary_ternary (p : Pins) (m : Mask) :
    ∀ r ∈ boundaryRows p m, r.length ≤ 3 := by
  have checked : (boundaryRows p m).all (fun r => decide (r.length ≤ 3)) = true := by
    rcases m with ⟨⟨a,b⟩,⟨c,d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem binary_cannot_represent (f : Formula) (binary : ∀ r ∈ f, r.length ≤ 2) :
    ¬ ∀ a : Nat → Bool, f.evalNAE a = CNF.evalNAE a [ternaryRow] := by
  intro same
  let zero : Nat → Bool := fun _ => false
  have accepted : f.evalNAE zero = true := (models_iff ..).mpr (fun r used => by
    have outside : ∃ v ∈ ([0,1,2] : List Nat), v ∉ r.map Prod.fst := by
      by_contra no
      push Not at no
      have count := (show ([0,1,2] : List Nat).Nodup by decide).length_le_of_subset no
      simp at count
      have small := binary r used
      omega
    obtain ⟨v,port,off⟩ := outside
    let only (x : Nat) := x == v
    have yes : CNF.evalNAE only [ternaryRow] = true := by
      rcases (by simpa using port : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> rfl
    have model := (models_iff ..).mp ((same only).trans yes) r used
    have singleton : CNF.evalNAE only [r] = true := (models_iff ..).mpr (fun t inside => by
      obtain rfl := List.mem_singleton.mp inside
      exact model)
    have agrees : CNF.evalNAE zero [r] = CNF.evalNAE only [r] := by
      apply CNF.evalNAE_congr
      intro x live
      have use : x ∈ r.map Prod.fst := by simpa [vars_cons,vars_nil] using live
      have dist : x ≠ v := fun eq => off (eq ▸ use)
      simp [zero,only,dist]
    exact (models_iff zero [r]).mp (agrees.trans singleton) r (by simp))
  rw [same zero] at accepted
  exact Bool.noConfusion accepted

private def broad : Formula :=
  [[(0,true),(1,true),(3,false)],
   [(2,true),(4,false),(5,false)],
   [(6,true),(7,true),(8,true)],
   [(0,false),(2,false),(6,true)],
   [(1,false),(4,true),(7,false)],
   [(3,false),(5,false),(8,true)],
   [(0,false),(4,true),(8,true)],
   [(1,false),(5,true),(6,false)],
   [(3,true),(2,true),(7,false)],
   [(0,false),(5,false),(7,true)],
   [(1,false),(2,false),(8,true)],
   [(3,false),(4,true),(6,false)]]

private def narrow : Formula :=
  [[(0,false),(1,true),(3,true)],
   [(2,true),(4,true),(5,true)],
   [(6,true),(7,true),(8,true)],
   [(0,false),(2,true),(6,true)],
   [(1,true),(4,true),(7,true)],
   [(3,true),(5,true),(8,true)],
   [(0,true),(4,true),(8,true)],
   [(1,true),(5,true),(6,true)],
   [(3,true),(2,true),(7,true)],
   [(0,true),(5,true),(7,true)],
   [(1,true),(2,true),(8,true)],
   [(3,true),(4,true),(6,true)]]

private def placeRight (f : Formula) : Formula := f.relabel (fun x => if x < 3 then x else x+6)

private def agreeCase : Formula := broad ++ placeRight broad
private def conflictCase : Formula := broad ++ placeRight narrow

theorem matched_supports :
    agreeCase.map (List.map Prod.fst) = conflictCase.map (List.map Prod.fst) := rfl

theorem concrete_sat : agreeCase.NAESatisfiable := by
  refine ⟨fun v => let x := if v < 9 then v else v-6
                  (104 : Nat).testBit (if x == 2 then 3 else if x == 3 then 2 else x),rfl⟩

private theorem broad_forbids_equal (a : Nat → Bool) (h : broad.evalNAE a = true)
    (sameFirst : a 0 = a 1) (sameSecond : a 0 = a 2) : False := by
  simp only [broad,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    ← sameFirst,← sameSecond] at h
  generalize a 0 = x0 at h
  generalize a 3 = x3 at h
  generalize a 4 = x4 at h
  generalize a 5 = x5 at h
  generalize a 6 = x6 at h
  generalize a 7 = x7 at h
  cases x0 <;> simp_all <;> cases x3 <;> simp_all <;> cases x4 <;> simp_all <;>
    cases x5 <;> simp_all <;> cases x6 <;> simp_all <;> cases x7 <;> simp_all

private theorem narrow_requires_equal (a : Nat → Bool) (h : narrow.evalNAE a = true) :
    a 0 = a 1 ∧ a 0 = a 2 := by
  simp only [narrow,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at h
  generalize a 0 = x0 at h ⊢
  generalize a 1 = x1 at h ⊢
  generalize a 2 = x2 at h ⊢
  generalize a 3 = x3 at h
  generalize a 4 = x4 at h
  generalize a 5 = x5 at h
  generalize a 6 = x6 at h
  generalize a 7 = x7 at h
  cases x0 <;> cases x1 <;> cases x2 <;> simp_all <;> cases x3 <;> simp_all <;> cases x4 <;> simp_all <;>
    cases x5 <;> simp_all <;> cases x6 <;> simp_all <;> cases x7 <;> simp_all

theorem concrete_unsat : ¬ conflictCase.NAESatisfiable := by
  rintro ⟨a,h⟩
  have both : broad.evalNAE a = true ∧ (placeRight narrow).evalNAE a = true := by
    simp only [conflictCase,CNF.evalNAE,CNF.eval_append,Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
  have right : narrow.evalNAE (a ∘ fun x => if x < 3 then x else x+6) = true := by
    simpa only [placeRight,CNF.evalNAE_relabel] using both.2
  have same := narrow_requires_equal _ right
  exact broad_forbids_equal a both.1 same.1 same.2

#guard mask (broad,(0,1,2)) (selected (broad,(0,1,2))) == ((false,true),(true,true))
#guard mask (narrow,(0,1,2)) (selected (narrow,(0,1,2))) == ((true,false),(false,false))

private def replay : Option Formula × Option Formula × Option Formula × Option Formula × Option Bool × Option Bool :=
  (TwoBoundary.advance agreeCase,TwoBoundary.advance conflictCase,advance agreeCase,advance conflictCase,
    solve agreeCase,solve conflictCase)

#guard replay == (none,none,some [ternaryRow],some [[]],some true,some false)
#eval replay

#print axioms boundary_ternary
#print axioms binary_cannot_represent
#print axioms matched_supports
#print axioms concrete_sat
#print axioms concrete_unsat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary
