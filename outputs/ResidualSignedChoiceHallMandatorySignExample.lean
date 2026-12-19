import ResidualSignedChoiceHallMandatorySignScan

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

def canCover : SignQuery := ([0,1,2],[0,1],[([0],[1]),([0],[2])])

def cannotCover : SignQuery := ([0,1,2],[0,1],[([0],[2]),([0],[2])])

def twoPending : SignQuery := ([0,1],[0,1],[([0,1],[])])

theorem close_positive : signedMatch canCover = some true := by decide +kernel

theorem close_negative : signedMatch cannotCover = some false := by decide +kernel

theorem outside_single_pending : signedMatch twoPending = none := by decide +kernel

theorem positive_first_sign_forced {choose : Fin 2 → Bool}
    (covered : Covers (demanded (mergeSigns canCover)) (fun i => signOptions canCover i (choose i))) :
    choose 0 = true := by
  let target : Token (mergeSigns canCover) := ⟨1,by decide⟩
  obtain ⟨i,hit⟩ := covered target (by decide)
  fin_cases i
  · change target ∈ signOptions canCover (0 : Fin 2) (choose 0) at hit
    cases h : choose 0
    · have absent : target ∉ signOptions canCover (0 : Fin 2) false := by decide
      exact (absent (h ▸ hit)).elim
    · rfl
  · change target ∈ signOptions canCover (1 : Fin 2) (choose 1) at hit
    cases h : choose 1
    · exact ((by decide : target ∉ signOptions canCover (1 : Fin 2) false) (h ▸ hit)).elim
    · exact ((by decide : target ∉ signOptions canCover (1 : Fin 2) true) (h ▸ hit)).elim

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
