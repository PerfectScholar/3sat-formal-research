import ResidualSignedChoiceHallPairedDemand

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

def fork (i : Fin 2) (sign : Bool) : Finset (Fin 4) :=
  if i = 0 then if sign then {0,2} else {0,1} else {1,3}

def requiredFour : Finset (Fin 4) := Finset.univ

theorem fork_first_pair_legal : PairPlan requiredFour fork {0} (fun _ => false) := by
  constructor
  · intro v chosen
    have same := Finset.mem_singleton.mp chosen
    subst v
    decide +kernel
  · intro i first j second distinct
    exact (distinct ((Finset.mem_singleton.mp first).trans (Finset.mem_singleton.mp second).symm)).elim

theorem fork_first_pair_loses_completion :
    ¬ matchesRequired (requiredFour \ pairedSlots fork {0} (fun _ => false))
      (remainingMenus fork {0} (fun _ => false)) := by
  rintro ⟨pick,_,legal,hits⟩
  have needed : (2 : Fin 4) ∈ requiredFour \ pairedSlots fork {0} (fun _ => false) := by decide +kernel
  obtain ⟨i,eq⟩ := hits 2 needed
  have allowed : (2 : Fin 4) ∈ remainingMenus fork {0} (fun _ => false) i := eq ▸ legal i
  have row : i.val = 1 := by
    apply Fin.ext
    have hi := i.val.isLt
    have distinct : i.val.val ≠ 0 := fun eq => i.property (Finset.mem_singleton.mpr (Fin.ext eq))
    change i.val.val = 1
    omega
  have impossible : (2 : Fin 4) ∉ alternatives fork i.val := by rw [row]; decide +kernel
  exact impossible (Finset.mem_sdiff.mp allowed).1

theorem fork_feasible : Feasible requiredFour fork := by
  let chosen (i : Fin 2) : Fin 4 := if i = 0 then 0 else 1
  refine ⟨fun _ => true,chosen,?_,?_,?_⟩
  · intro i j same
    fin_cases i <;> fin_cases j <;> simp [chosen] at same ⊢
  · intro i
    fin_cases i <;> decide +kernel
  · intro k _
    fin_cases k
    · exact ⟨0,by decide +kernel⟩
    · exact ⟨1,by decide +kernel⟩
    · exact ⟨0,by decide +kernel⟩
    · exact ⟨1,by decide +kernel⟩

theorem fork_needs_two_pairs {chosen : Finset (Fin 2)} {sign : Fin 2 → Bool}
    (valid : PairPlan requiredFour fork chosen sign)
    (rest : matchesRequired (requiredFour \ pairedSlots fork chosen sign) (remainingMenus fork chosen sign)) :
    chosen.card = 2 := by
  have bound := (pair_count_bounds valid rest).1
  have lower : 2 ≤ chosen.card := bound
  exact le_antisymm (Finset.card_le_univ chosen) lower

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
