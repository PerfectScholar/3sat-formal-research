import ResidualIndependentBinaryPhaseCover

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover

def allowsPaired (i : Fin 2) (j : Fin 4) : Bool := j.val == i.val + 1

def blocksSecond (i : Fin 2) (j : Fin 4) : Bool := i.val == 0 && allowsPaired i j

theorem paired_accepts : factorCheck 2 4 allowsPaired = true := by decide +kernel

theorem blocked_rejects : factorCheck 2 4 blocksSecond = false := by decide +kernel

theorem four_rows_need_four_phases {P : Type} [Fintype P]
    {bank : P → Cslib.Logic.PL.CNF (Fin 2 × Fin 4)} (small : ∀ p r, r ∈ bank p → r.length ≤ 2)
    (exact : ∀ a, (∃ p, (bank p).eval a = true) ↔
      (∃ p : Fin 2 → Bool, (splitInput 2).eval (Sum.elim a p) = true)) :
    4 ≤ Fintype.card P := actual_split_requires_phases small exact

#eval ((splitInput 2).length, factorCheck 2 4 allowsPaired, factorCheck 2 4 blocksSecond)

#print axioms oneHot_goal
#print axioms hits_oneHot
#print axioms hits_goal
#print axioms small_block
#print axioms phase_box
#print axioms box_family_exact
#print axioms replace_phases
#print axioms rows_exact
#print axioms rows_binary
#print axioms rows_count
#print axioms binary_bank_iff_box_cover
#print axioms word_box_bound
#print axioms phase_count_lower
#print axioms two_choices_one_box
#print axioms four_choices_cover
#print axioms four_choices_lower
#print axioms factorCheck_exact
#print axioms candidates_spec
#print axioms candidates_count
#print axioms findShort_computes
#print axioms block_queries
#print axioms factorCheck_queries
#print axioms ternary_two_blocks_lower
#print axioms ternary_two_blocks_cover
#print axioms splitInput_width
#print axioms splitInput_count
#print axioms splitInput_projects
#print axioms actual_split_requires_phases
#print axioms actual_split_attains_bound
#print axioms split_factorCheck_exact
#print axioms paired_accepts
#print axioms blocked_rejects
#print axioms four_rows_need_four_phases

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover

