import ResidualBinaryBankHullBarrier
import ResidualPairEraseSemanticHardnessNative

namespace CanonicalResidual.BinaryBankHull.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 770000

abbrev encBanks := encList encCNF

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary

theorem flipped_poly : ComputableInPolyTime flipped L L :=
  (binary_add' (fst N B) (const 3)).prod (bool_not.comp (snd N B))

theorem denial_poly : ComputableInPolyTime denial R C :=
  map (cons' flipped_poly (const (encOut := R) []))

theorem build_poly : ComputableInPolyTime build C encBanks :=
  listAppend' (const (encOut := encBanks) gates) (map denial_poly)

def prepare (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then f else PairEraseSemantic.emptyCube

def reduce (f : CNF Nat) : Banks := build (prepare f)

theorem prepare_shape (f : CNF Nat) : (prepare f).IsExactThreeDistinct := by
  cases check : EUThreeSAT.syntaxCheck f
  · simpa [prepare,check] using PairEraseSemantic.emptyCube_width
  · simpa [prepare,check] using (EUThreeSAT.syntaxCheck_iff f).mp check

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f ∈ EUThreeSAT := by
  change (prepare f).Satisfiable ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  cases check : EUThreeSAT.syntaxCheck f
  · have no : ¬ f.IsExactThreeDistinct := fun h =>
      Bool.false_ne_true (check.symm.trans ((EUThreeSAT.syntaxCheck_iff f).mpr h))
    simp [prepare,check,no,PairEraseSemantic.emptyCube_unsat]
  · simp [prepare,check,(EUThreeSAT.syntaxCheck_iff f).mp check]

theorem reduce_poly : ComputableInPolyTime reduce C encBanks :=
  build_poly.comp (EUThreeSAT.computableInPolyTime_syntaxCheck.ite id' (const PairEraseSemantic.emptyCube))

theorem reduce_unit_shape (f : CNF Nat) : UnitShape (reduce f) :=
  build_unit_shape (prepare_shape f)

theorem reduce_binary (f : CNF Nat) : ∀ g ∈ reduce f,∀ r ∈ g,r.length ≤ 2 :=
  shape_binary (prepare f)

theorem reduce_reverse (f : CNF Nat) : Reverse (reduce f) ↔ f ∉ EUThreeSAT :=
  (reverse_iff_unsat (prepare f)).trans (not_congr (prepare_sat f))

theorem reduce_compact (f : CNF Nat) : compact (hull (reduce f)) = [] :=
  fixed_compact_hull (prepare f)

def bankCheck (g : CNF Nat) : Bool :=
  decide (g.length ≤ 3) && (g.all (fun r => decide (r.length = 1)) && TwoSAT.solve g)

theorem bankCheck_iff (g : CNF Nat) :
    bankCheck g = true ↔ g.length ≤ 3 ∧ (∀ r ∈ g,r.length = 1) ∧ g.Satisfiable := by
  rw [bankCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    TwoSAT.solve_eq_true_iff]
  simp only [decide_eq_true_eq]
  refine ⟨fun ⟨size,units,_fit,good⟩ => ⟨size,units,good⟩,fun ⟨size,units,good⟩ => ⟨size,units,?_,good⟩⟩
  intro r hr
  rw [units r hr]
  decide

theorem bankCheck_poly : ComputableInPolyTime bankCheck C B := by
  have small := unary_le' (length_list R) (const (encOut := U) 3)
  have unit := decide_eq' (length_list L) (const (encOut := U) 1)
  have each := allWithInput (test := fun (_ : CNF Nat) r => decide (r.length = 1)) id'
    (unit.comp (snd C R))
  exact bool_and' small (bool_and' each TwoSAT.computableInPolyTime_solve)

def shapeCheck (fs : Banks) : Bool := fs.all bankCheck

theorem shapeCheck_iff (fs : Banks) : shapeCheck fs = true ↔ UnitShape fs := by
  simp [shapeCheck,List.all_eq_true,bankCheck_iff,UnitShape]

theorem shapeCheck_poly : ComputableInPolyTime shapeCheck encBanks B :=
  allWithInput (test := fun (_ : Banks) g => bankCheck g) id'
    (bankCheck_poly.comp (snd encBanks C))

end CanonicalResidual.BinaryBankHull.Barrier
