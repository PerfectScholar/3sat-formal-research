import ResidualWideRelativeCompletionNative

namespace CanonicalResidual.WideRelativeCompletion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open SameScopeTrim (Names Table Words)
open ScopeConsistency (Word)

set_option maxHeartbeats 1250000

def testCandidate (s : State) (q : Request) : Option State :=
  if q.2.all (fun w => !(check s q.1.1 w)) then some s else none

def samePositive (q r : Request) : Bool := decide (q.1 = r.1)

/-- The equal-table branch builds the candidate once. Each negative list is still checked. -/
def compilePair (q r : Request) : Option State × Option State :=
  if samePositive q r then
    let s := candidate q.1
    (testCandidate s q,testCandidate s r)
  else (compile q,compile r)

theorem compile_pair_exact (q r : Request) : compilePair q r = (compile q,compile r) := by
  by_cases h : q.1 = r.1
  · simp only [compilePair,samePositive,decide_eq_true h,ite_true]
    exact Prod.ext rfl (by simp only [testCandidate,compile,h])
  · simp only [compilePair,samePositive,decide_eq_false h,Bool.false_eq_true,ite_false]

theorem same_positives_different_checks :
    let q : Request := (([0],[[true]]),[])
    let r : Request := (([0],[[true]]),[[true]])
    samePositive q r = true ∧ (compilePair q r).1.isSome = true ∧ (compilePair q r).2 = none := by
  decide +kernel

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev T := encPair Ns Ws
private abbrev I := encPair T Ws
private abbrev M := encPair XORSAT.encoding encCNF
private abbrev O := encOption M

theorem test_candidate_poly : ComputableInPolyTime (fun p : State × Request => testCandidate p.1 p.2)
    (encPair M I) O := by
  let X := encPair M I
  let arg := fst X W
  let run := check_poly.comp (arg.fst'.prod (arg.snd'.fst'.fst'.prod (snd X W)))
  have valid := allWithInput (test := fun (p : State × Request) w => !(check p.1 p.2.1.1 w))
    (snd M I).snd' (bool_not.comp run)
  exact valid.ite ((optionSome M).comp (fst M I)) (const (encOut := O) none)

theorem same_positive_poly : ComputableInPolyTime (fun p : Request × Request => samePositive p.1 p.2)
    (encPair I I) B := decide_eq' (fst I I).fst' (snd I I).fst'

theorem compile_pair_poly : ComputableInPolyTime (fun p : Request × Request => compilePair p.1 p.2)
    (encPair I I) (encPair O O) := by
  let Q := encPair I I
  let saved := (id' (encIn := Q)).prod (candidate_poly.comp (fst I I).fst')
  let action := fst Q M
  let shared := snd Q M
  have left := test_candidate_poly.comp (shared.prod action.fst')
  have right := test_candidate_poly.comp (shared.prod action.snd')
  have separate := (compile_poly.comp (fst I I)).prod (compile_poly.comp (snd I I))
  exact same_positive_poly.ite ((left.prod right).comp saved) separate

end CanonicalResidual.WideRelativeCompletion
