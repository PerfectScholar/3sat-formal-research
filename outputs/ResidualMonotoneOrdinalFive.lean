import ResidualMonotoneCoupledSupport

/-! Replace symbolic dictionary scans by arithmetic ranks for the five-auxiliary instance. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open Cslib.Logic.PL
open MonotoneSynthesis (sides)

private def digit (b : Bool) : Nat := if b then 1 else 0

private def pairsBefore (i : Nat) : Nat := i * (9 - i) / 2

private def triplesBefore (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 6
  | _ => 9

def guardOrdinalFive : Pattern → Nat
  | [(x, b)] => 2 * x + digit b
  | [(x, b), (y, c)] => 10 + 4 * (pairsBefore x + (y - (x + 1))) + 2 * digit b + digit c
  | [(x, b), (y, c), (z, d)] =>
      50 + 8 * (triplesBefore x + (pairsBefore y - pairsBefore (x + 1)) + (z - (y + 1))) +
        4 * digit b + 2 * digit c + digit d
  | _ => 0

private def choiceOrdinalFive (s : Bool) (g : Pattern) : Nat :=
  1536 + 7 * (130 * digit s + guardOrdinalFive g)

def atomOrdinalFive : Atom → Nat
  | .offer v q => 32 * v + q
  | .witness v w q => 384 + 32 * (6 * v + (w - 6)) + q
  | .choose s g => choiceOrdinalFive s g
  | .present s g v => choiceOrdinalFive s g + 1 + v % 6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkedOrdinalTable : ((atoms 5).zipIdx).all (fun (a, n) => atomOrdinalFive a == n) = true := by
  decide +kernel

theorem atomOrdinalFive_eq {a : Atom} (present : a ∈ atoms 5) : atomOrdinalFive a = (atoms 5).idxOf a := by
  let j := (atoms 5).idxOf a
  have bound : j < (atoms 5).length := List.idxOf_lt_length_of_mem present
  have occurs : (atoms 5)[j]? = some a := by
    rw [List.getElem?_eq_getElem bound]
    exact congrArg some (List.getElem_idxOf bound)
  have indexed : (a, j) ∈ (atoms 5).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr occurs
  exact beq_iff_eq.mp (List.all_eq_true.mp checkedOrdinalTable _ indexed)

def fastNumberedFive : CNF Nat := (formula 5).map fun row => row.map fun (a, sign) => (atomOrdinalFive a, sign)

theorem fastNumberedFive_eq : fastNumberedFive = numbered 5 := by
  unfold fastNumberedFive numbered
  apply List.map_congr_left
  intro row used
  apply List.map_congr_left
  intro l listed
  exact Prod.ext (atomOrdinalFive_eq (member_numbered used listed)) rfl

def fastCrossingFive : CNF Nat :=
  (List.range 5).flatMap fun x => sides.map fun bit =>
    [(atomOrdinalFive (.choose false [(x, bit)]), false),
     (atomOrdinalFive (.choose true [(x, !bit)]), false)]

theorem fastCrossingFive_eq : fastCrossingFive = crossingNumbered 5 := by
  unfold fastCrossingFive crossingNumbered
  apply List.flatMap_congr
  intro x column
  apply List.map_congr_left
  intro bit _
  have early (s : Bool) (b : Bool) : Atom.choose s [(x, b)] ∈ atoms 5 :=
    choose_numbered (guards_iff.mpr ⟨List.singleton_sublist.mpr column, by simp, by simp⟩)
  simp only [atomOrdinalFive_eq (early false bit), atomOrdinalFive_eq (early true (!bit))]

def fastSourceFive : CNF Nat := fastNumberedFive ++ fastCrossingFive

theorem fastSourceFive_eq : fastSourceFive = numbered 5 ++ crossingNumbered 5 := by
  rw [fastSourceFive, fastNumberedFive_eq, fastCrossingFive_eq]

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.fastSourceFive_eq
