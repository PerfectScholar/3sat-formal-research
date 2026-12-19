import ResidualJointPivot
import ResidualPairProjectionNative
import ResidualUniqueAutarky

/-! The budget check counts the surviving phase product before generating any resolvents. -/
namespace CanonicalResidual.JointPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input)

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encPool := encList encCNF
private abbrev encInput := PairProjection.encInput

theorem dominates_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => dominates p.1 p.2)
    (encPair encCNF encCNF) encBool := by
  let enc := encPair encCNF encCNF
  let len := length_list encRow
  let left := fst encCNF encCNF
  let right := snd encCNF encCNF
  have subset := allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.contains r) left
    (contains (fst enc encRow).snd' (snd enc encRow))
  exact bool_and' (unary_lt' (len.comp left) (len.comp right)) subset

theorem prune_poly : ComputableInPolyTime prune encPool encPool := by
  let context := encPair encPool encCNF
  have scan := anyWithInput (test := fun (p : List (CNF Nat) × CNF Nat) g => dominates g p.2)
    (fst encPool encCNF) (dominates_poly.comp ((snd context encCNF).prod (fst context encCNF).snd'))
  have keep : ComputableInPolyTime undominated encPool encPool := filterWithInput id' (bool_not.comp scan)
  exact keep.comp (AutarkyProfile.dedup_poly encCNF)

theorem pool_poly : ComputableInPolyTime pool encInput encPool :=
  cons' (PairProjection.phase_poly false false) (cons' (PairProjection.phase_poly false true)
    (cons' (PairProjection.phase_poly true false) (cons' (PairProjection.phase_poly true true) (const []))))

theorem slot_poly (i : Nat) : ComputableInPolyTime (fun fs => slot fs i) encPool encCNF :=
  (listGetD (encA := encCNF) (encL := encPool) ([[]] : CNF Nat)).comp
    (id'.prod (const (encOut := encUnary) i))

theorem emit_poly : ComputableInPolyTime emit encPool encCNF := by
  have left := CrossingProjection.resolve_poly.comp ((slot_poly 0).prod (slot_poly 1))
  have right := CrossingProjection.resolve_poly.comp ((slot_poly 2).prod (slot_poly 3))
  exact CrossingProjection.resolve_poly.comp (left.prod right)

theorem summaryCount_poly : ComputableInPolyTime summaryCount encInput encUnary := by
  let len (i : Nat) := (length_list encRow).comp (slot_poly i)
  exact (unary_mul' (unary_mul' (len 0) (len 1)) (unary_mul' (len 2) (len 3))).comp
    (prune_poly.comp pool_poly)

theorem eligible_poly : ComputableInPolyTime eligible encInput encBool :=
  unary_le' summaryCount_poly ((length_list encRow).comp PairProjection.localRows_poly)

set_option maxHeartbeats 800000 in
theorem output_poly : ComputableInPolyTime output encInput encCNF := by
  have clean : ComputableInPolyTime (fun f : CNF Nat => f.map List.dedup) encCNF encCNF :=
    map (AutarkyProfile.dedup_poly encLit)
  exact listAppend' PairProjection.outsideRows_poly (clean.comp (emit_poly.comp (prune_poly.comp pool_poly)))

def tryPair (p : Input) : Option (CNF Nat) := if eligible p then some (output p) else none

theorem tryPair_poly : ComputableInPolyTime tryPair encInput (encOption encCNF) :=
  eligible_poly.ite ((optionSome encCNF).comp output_poly) (const none)

theorem tryPair_correct {p : Input} {g : CNF Nat} (hit : tryPair p = some g) :
    g.length ≤ p.1.length ∧ ∀ a, g.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  by_cases ok : eligible p = true
  · have same : output p = g := by simpa [tryPair,ok] using hit
    subst g
    exact ⟨output_rows ok,output_exact p⟩
  · simp [tryPair,ok] at hit

end CanonicalResidual.JointPivot

#print axioms CanonicalResidual.JointPivot.summaryCount_poly
#print axioms CanonicalResidual.JointPivot.tryPair_poly
#print axioms CanonicalResidual.JointPivot.tryPair_correct
