import ResidualFourChoiceRecodingSplit

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Tests

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

private def twist (x : Choice) : Choice := (x.2,x.1 ^^ x.2)
private def advance (p : Mode) : Mode := p+1

private theorem functional_modes (f : Choice → Choice) (p q : Mode) :
    Compatible (fun a b => b = f a) p q ↔
      ∀ a b c, f (median p a b c) = median q (f a) (f b) (f c) := by
  constructor
  · intro agree a b c
    exact (agree a b c (f a) (f b) (f c) rfl rfl rfl).symm
  · rintro agree a b c _ _ _ rfl rfl rfl
    exact (agree a b c).symm

theorem equality_modes : ∀ p q : Mode,
    (∀ a b c : Choice, median p a b c = median q a b c) ↔ p = q := by decide +kernel

theorem twist_modes : ∀ p q : Mode,
    (∀ a b c : Choice, twist (median p a b c) = median q (twist a) (twist b) (twist c)) ↔
      q = advance p := by decide +kernel

def triangle (closing : Choice → Choice) : Edges 3 := fun i j a b =>
  if i.val + 1 = j.val then b == a else if i.val = 2 ∧ j.val = 0 then b == closing a else true

def sameTriangle : Edges 3 := triangle id

def twistedTriangle : Edges 3 := triangle twist

def incompatiblePins : Edges 3 := fun i j a b =>
  if i = 0 ∧ j = 0 then (a == (false,false)) && (b == (false,false))
  else if i = 1 ∧ j = 1 then (a == (true,true)) && (b == (true,true))
  else sameTriangle i j a b

private theorem closing_modes (p q : Mode) :
    Compatible (fun a b => twistedTriangle 2 0 a b = true) p q ↔ q = advance p := by
  have eq : (fun a b => twistedTriangle 2 0 a b = true) = (fun a b => b = twist a) := by
    funext a b
    apply propext
    change (b == twist a) = true ↔ b = twist a
    exact beq_iff_eq
  rw [eq]
  exact (functional_modes _ _ _).trans (twist_modes _ _)

theorem twisted_has_model : ∃ a, original twistedTriangle a := by
  refine ⟨fun _ => (false,false),fun i j => ?_⟩
  simp [twistedTriangle,triangle,twist]

theorem twisted_each_edge_allows_left_mode (i j : Fin 3) (p : Mode) :
    ∃ q, Compatible (fun a b => twistedTriangle i j a b = true) p q := by
  by_cases next : i.val + 1 = j.val
  · have eq : (fun a b => twistedTriangle i j a b = true) = (fun a b => b = id a) := by
      funext a b
      apply propext
      unfold twistedTriangle triangle
      rw [ite_eq_left next]
      exact beq_iff_eq
    rw [eq]
    exact ⟨p,(functional_modes id p p).mpr (by simp)⟩
  · by_cases last : i.val = 2 ∧ j.val = 0
    · have eq : (fun a b => twistedTriangle i j a b = true) = (fun a b => b = twist a) := by
        funext a b
        apply propext
        unfold twistedTriangle triangle
        rw [ite_eq_right next,ite_eq_left last]
        exact beq_iff_eq
      rw [eq]
      exact ⟨advance p,(functional_modes twist p (advance p)).mpr ((twist_modes _ _).mpr rfl)⟩
    · have eq : (fun a b => twistedTriangle i j a b = true) = (fun _ _ => True) := by
        funext a b
        unfold twistedTriangle triangle
        rw [ite_eq_right next,ite_eq_right last]
        simp
      rw [eq]
      exact ⟨p,fun _ _ _ _ _ _ _ _ _ => trivial⟩

theorem twisted_has_no_uniform_recoding : ¬ ∃ w, recoding twistedTriangle w := by
  rintro ⟨w,works⟩
  have step01 : w 0 = w 1 := (equality_modes _ _).mp ((functional_modes id _ _).mp
    (by simpa [twistedTriangle,triangle] using works 0 1))
  have step12 : w 1 = w 2 := (equality_modes _ _).mp ((functional_modes id _ _).mp
    (by simpa [twistedTriangle,triangle] using works 1 2))
  have close := (closing_modes _ _).mp (works 2 0)
  have noFixed : ∀ p : Mode, p ≠ advance p := by decide +kernel
  exact noFixed (w 2) (step12.symm.trans (step01.symm.trans close))

theorem twisted_split_sat : (splitWithEdges twistedTriangle).Satisfiable :=
  (splitWithEdges_exact twistedTriangle).mpr twisted_has_model

theorem twisted_declines : solveRecoded twistedTriangle = none := by
  cases eq : solveRecoded twistedTriangle with
  | none => rfl
  | some answer =>
      exact (twisted_has_no_uniform_recoding ((solveRecoded_defined _).mp (by simp [eq]))).elim


end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Tests

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

#print axioms decode_encode
#print axioms encode_decode
#print axioms median_recoded
#print axioms median_repeat
#print axioms median_recombine
#print axioms recoding_modes_complete
#print axioms compatibility_recoded
#print axioms complete_column
#print axioms complete_row
#print axioms modeMedian_repeat
#print axioms compatibility_modeMedian
#print axioms mem_choices
#print axioms mem_choicePairs
#print axioms allowedPairs_spec
#print axioms compatibilityCheck_exact
#print axioms allowedPairs_count
#print axioms compatibility_checks_count
#print axioms read_tabulate
#print axioms eliminate_base
#print axioms eliminate_pair
#print axioms eliminate_closed
#print axioms eliminate_exact
#print axioms decideModes_exact
#print axioms recoverModes_sound
#print axioms recoverModes_complete
#print axioms recodingNetwork_closed
#print axioms admitsRecoding_exact
#print axioms eliminationEntries_bound
#print axioms left_pack
#print axioms right_pack
#print axioms pack_reads
#print axioms localCNF_exact
#print axioms localCNF_width
#print axioms localCNF_count
#print axioms combined_exact
#print axioms combined_width
#print axioms combined_count
#print axioms bitName_injective
#print axioms solveNumberedBinary_exact
#print axioms solveNumberedBinary_poly
#print axioms recoding_recovered
#print axioms solveRecoded_exact
#print axioms solveRecoded_defined
#print axioms fromIndex_inverse
#print axioms choiceIndex_inverse
#print axioms splitWithEdges_exact
#print axioms solveSplitWithEdges_exact
#print axioms Tests.equality_modes
#print axioms Tests.twist_modes
#print axioms Tests.twisted_has_model
#print axioms Tests.twisted_each_edge_allows_left_mode
#print axioms Tests.twisted_has_no_uniform_recoding
#print axioms Tests.twisted_split_sat
#print axioms Tests.twisted_declines

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

