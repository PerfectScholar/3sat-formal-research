import ResidualModeProjectionNativeCompile

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Controls

open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def three : List Choice := [(false,false),(false,true),(true,false)]

def rotate : Choice → Choice
  | (false,false) => (false,true)
  | (false,true) => (true,false)
  | (true,false) => (false,false)
  | (true,true) => (true,true)

def linked : SquareInput := ([0,1],[((0,1),three.map (fun x => (x,rotate x)))])

theorem linked_three_choices : (relation linked 0 1).length = 3 := by decide +kernel


private theorem has_decision {s : SquareInput} (present : (recognize s).isSome = true) :
    ∃ v, solveSquareInput s = some v := by
  cases h : recognize s with
  | none => simp [h] at present
  | some w => exact ⟨Cslib.Complexity.TwoSAT.solve (numbered s w),by simp [solveSquareInput,h]⟩


private def twoModes (i : Nat) : Mode := if i = 0 then 0 else 1

private theorem check_semantic (s : SquareInput) (i j : Nat) (p q : Mode) :
    checks (relation s i j) p q = true ↔ Compatible (fun a b => legalPair s i j a b = true) p q := by
  rw [checks_exact]
  simp only [Compatible,relation,List.mem_filter,mem_choicePairs,true_and]

private theorem linked_recodes : IsRecoding linked twoModes := by
  intro i hi j hj
  simp only [linked,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with (rfl | rfl) <;> rcases hj with (rfl | rfl)
  · simp [Compatible,legalPair,linked]
  · exact (check_semantic linked 0 1 0 1).mp (by decide +kernel)
  · simp [Compatible,legalPair,linked]
  · simp [Compatible,legalPair,linked]

private theorem linked_model : SquareModel linked (fun i => (false,i != 0)) := by
  intro i hi j hj
  simp only [linked,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with (rfl | rfl) <;> rcases hj with (rfl | rfl) <;> decide +kernel

theorem linked_sat : solveSquareInput linked = some true := by
  have used := (recognize_exact linked).mpr ⟨twoModes,linked_recodes⟩
  obtain ⟨b,hit⟩ := has_decision used
  rw [(solve_squared_exact hit).mpr ⟨_,linked_model⟩] at hit
  exact hit

theorem linked_common_mode_fails :
    modes.all (fun a => !checks (relation linked 0 1) a a) = true := by decide +kernel

def singleton (i : Nat) (a : Choice) : Constraint := ((i,i),[(a,a)])

def opposed : SquareInput :=
  (linked.1,linked.2 ++ [singleton 0 (false,false),singleton 1 (true,false)])


private theorem opposed_impossible : ¬ ∃ a, SquareModel opposed a := by
  rintro ⟨a,works⟩
  have zero := works 0 (by decide) 0 (by decide)
  have one := works 1 (by decide) 1 (by decide)
  have a₀ : a 0 = (false,false) := by
    simpa [opposed,linked,singleton,legalPair,List.contains_iff_mem] using zero
  have a₁ : a 1 = (true,false) := by
    simpa [opposed,linked,singleton,legalPair,List.contains_iff_mem] using one
  have edge := works 0 (by decide) 1 (by decide)
  have no : legalPair opposed 0 1 (false,false) (true,false) = false := by decide +kernel
  rw [a₀,a₁,no] at edge
  contradiction

private theorem opposed_recodes : IsRecoding opposed twoModes := by
  intro i hi j hj
  simp only [opposed,linked,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with (rfl | rfl) <;> rcases hj with (rfl | rfl)
  · exact (check_semantic opposed 0 0 0 0).mp (by decide +kernel)
  · exact (check_semantic opposed 0 1 0 1).mp (by decide +kernel)
  · simp [Compatible,legalPair,opposed,linked,singleton]
  · exact (check_semantic opposed 1 1 1 1).mp (by decide +kernel)

theorem opposed_unsat : solveSquareInput opposed = some false := by
  have used := (recognize_exact opposed).mpr ⟨twoModes,opposed_recodes⟩
  obtain ⟨b,hit⟩ := has_decision used
  have rejected : b = false := Bool.eq_false_of_not_eq_true (opposed_impossible ∘ (solve_squared_exact hit).mp)
  simpa only [rejected] using hit

private abbrev a : Choice := (false,false)
private abbrev b : Choice := (false,true)
private abbrev c : Choice := (true,false)

private def first : Relation := [(a,b),(a,c),(b,a),(c,a)]
private def second : Relation := [(a,c),(b,b),(c,a)]
private def third : Relation := [(a,c),(b,a),(c,a),(c,b)]

def loop : SquareInput := ([0,1,2],[((0,1),first),((1,2),second),((2,0),third)])

private theorem no_modes : ∀ p q r : Mode,
    checks first p q = true → checks second q r = true → checks third r p = true → False := by
  decide +kernel

theorem loop_abstains : solveSquareInput loop = none := by
  have impossible : ¬ ∃ w, IsRecoding loop w := by
    rintro ⟨w,works⟩
    have h₁ := (check_semantic loop 0 1 (w 0) (w 1)).mpr (works 0 (by decide) 1 (by decide))
    have h₂ := (check_semantic loop 1 2 (w 1) (w 2)).mpr (works 1 (by decide) 2 (by decide))
    have h₃ := (check_semantic loop 2 0 (w 2) (w 0)).mpr (works 2 (by decide) 0 (by decide))
    have e₁ : relation loop 0 1 = first := by decide +kernel
    have e₂ : relation loop 1 2 = second := by decide +kernel
    have e₃ : relation loop 2 0 = third := by decide +kernel
    exact no_modes _ _ _ (e₁ ▸ h₁) (e₂ ▸ h₂) (e₃ ▸ h₃)
  cases result : solveSquareInput loop with
  | none => rfl
  | some decision => exact (impossible ((solve_squared_defined loop).mp (by simp [result]))).elim

theorem loop_sat : SquareModel loop (fun i => if i = 0 then a else b) := by
  intro i hi j hj
  simp only [loop,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with (rfl | rfl | rfl) <;> rcases hj with (rfl | rfl | rfl) <;> decide +kernel

#print axioms linked_three_choices
#print axioms linked_sat
#print axioms linked_common_mode_fails
#print axioms opposed_unsat
#print axioms loop_abstains
#print axioms loop_sat

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Controls
