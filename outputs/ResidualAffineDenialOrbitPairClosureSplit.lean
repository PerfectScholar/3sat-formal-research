import ResidualAffineDenialOrbitPairClosureNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (encSystem)
open AffineClauseLearning (pin)
open AffineClauseVolume (cons_holds)
open PeriodQuotient (Good)

set_option maxHeartbeats 4600000
set_option maxRecDepth 23000
attribute [local irreducible] ComputableInPolyTime

def pinPair (p : Feedback.Input) (x y : Nat) (b c : Bool) : Feedback.Input :=
  (Feedback.bare (pin (x,b) :: pin (y,c) :: (Feedback.origin p).1),p.2)

def refutesPair (p : Feedback.Input) (x y : Nat) : Bool :=
  refutes (pinPair p x y false false) && refutes (pinPair p x y false true) &&
  refutes (pinPair p x y true false) && refutes (pinPair p x y true true)

def findSplit (p : Feedback.Input) : Bool :=
  let names := Feedback.names p
  names.any fun x => names.any fun y => decide (x < y) && refutesPair p x y

attribute [local irreducible] refutes in
theorem refutesPair_at {p : Feedback.Input} {x y : Nat} (hit : refutesPair p x y = true)
    (b c : Bool) : refutes (pinPair p x y b c) = true := by
  simp only [refutesPair,Bool.and_eq_true] at hit
  cases b <;> cases c
  · exact hit.1.1.1
  · exact hit.1.1.2
  · exact hit.1.2
  · exact hit.2

theorem refutesPair_sound {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) {x y : Nat}
    (hit : refutesPair p x y = true) {a : Assignment} (fit : (CollectiveCover.conditioned p.1).Holds a) :
    ∃ t ∈ p.2, signature t.1 a ∈ t.2 := by
  have pins : (CollectiveCover.conditioned (pinPair p x y (a x) (a y)).1).Holds a := by
    change (CollectiveCover.conditioned
      (Feedback.bare (pin (x,a x) :: pin (y,a y) :: (Feedback.origin p).1))).Holds a
    rw [PairHull.bare_conditioned]
    exact (cons_holds ..).mpr ⟨rfl,(cons_holds ..).mpr ⟨rfl,fit⟩⟩
  exact refutes_sound (p := pinPair p x y (a x) (a y)) good (refutesPair_at hit (a x) (a y)) pins

theorem findSplit_sound {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) (hit : findSplit p = true)
    {a : Assignment} (fit : (CollectiveCover.conditioned p.1).Holds a) :
    ∃ t ∈ p.2, signature t.1 a ∈ t.2 := by
  obtain ⟨x,_,seen⟩ := List.any_eq_true.mp hit
  obtain ⟨y,_,both⟩ := List.any_eq_true.mp seen
  exact refutesPair_sound (x := x) (y := y) good (Bool.and_eq_true_iff.mp both).2 fit

private abbrev G := encSystem
private abbrev B := encBool
private abbrev N := encNat
private abbrev T := encPair G (encList encBits)
private abbrev Ts := encList T
private abbrev F := encPair (encPair G G) encBits
private abbrev I := encPair F Ts
private abbrev J := encPair (encPair I N) N

theorem pinPair_poly (b c : Bool) : ComputableInPolyTime
    (fun p : (Feedback.Input × Nat) × Nat => pinPair p.1.1 p.1.2 p.2 b c) J I := by
  let input := fst (encPair I N) N
  let left := AffineClauseLearning.pin_poly.comp (input.snd'.prod (const (encOut := B) b))
  let right := AffineClauseLearning.pin_poly.comp ((snd (encPair I N) N).prod (const (encOut := B) c))
  let base := CollectiveCover.conditioned_poly.comp input.fst'.fst'
  exact (Feedback.bare_poly.comp (cons' left (cons' right base))).prod input.fst'.snd'

theorem refutesPair_poly :
    ComputableInPolyTime (fun p : (Feedback.Input × Nat) × Nat => refutesPair p.1.1 p.1.2 p.2) J B := by
  let ask b c := refutes_poly.comp (pinPair_poly b c)
  exact bool_and' (bool_and' (bool_and' (ask false false) (ask false true)) (ask true false)) (ask true true)

theorem findSplit_poly : ComputableInPolyTime findSplit I B := by
  let x := (fst (encPair I N) N).snd'
  let y := snd (encPair I N) N
  let sorted := binary_lt' x y
  let inner := anyWithInput (test := fun (p : Feedback.Input × Nat) y => decide (p.2 < y) && refutesPair p.1 p.2 y)
    (Feedback.names_poly.comp (fst I N)) (bool_and' sorted refutesPair_poly)
  exact anyWithInput (test := fun (p : Feedback.Input) x => (Feedback.names p).any fun y =>
    decide (x < y) && refutesPair p x y) Feedback.names_poly inner

#print axioms refutesPair_sound
#print axioms findSplit_sound
#print axioms findSplit_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure
