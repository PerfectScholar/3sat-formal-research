import ModThreePairMasksPrimeHorn
import ModThreePairMasksBucketNative
import ResidualHornOrientationNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CoordinateMasks (activeSupport_poly)

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encElem
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev Us := encList U

set_option maxHeartbeats 2150000
set_option maxRecDepth 16600
attribute [local irreducible] ComputableInPolyTime

private theorem full_words_poly (fuel : Nat) : ComputableInPolyTime (fullWords fuel) Us C := by
  induction fuel with
  | zero => exact const [[]]
  | succ k ih =>
    let rest := ih.comp (tail (encA := U))
    let name := unary_to_binary.comp (headD (encA := U) (encL := Us) 0)
    have empty : ComputableInPolyTime (List.isEmpty (α := Nat)) Us B := by fun_prop
    let add (b : Bool) := mapWithInput
      (f := fun (ns : List Nat) w => (ns.headD 0,b)::w) rest
      (cons' (((name.comp (fst Us R)).prod (const b))) (snd Us R))
    refine (empty.ite (const [[]]) (listAppend' (add false) (add true))).of_enc_eq ?_
    intro ns
    cases ns <;> rfl

private theorem support_poly : ComputableInPolyTime support encRow Us :=
  (map (snd E U)).comp activeSupport_poly

private theorem all_local_poly : ComputableInPolyTime (fun r : Row => fullWords 4 (support r)) encRow C :=
  (full_words_poly 4).comp support_poly

theorem local_poly : ComputableInPolyTime localCNF encRow C :=
  (map Bucket.deny_poly).comp (filterWithInput (test := fun (r : Row) w => Bucket.score r w == 2)
    all_local_poly (beq Bucket.score_poly (const 2)))

theorem compile_poly : ComputableInPolyTime compile S (encOption C) := by
  let thin := unary_le' ((length_list U).comp support_poly) (const 4)
  let check := allWithInput (test := fun (_ : System) r => bounded r) id' (thin.comp (snd S encRow))
  let all := flatMapWithInput (f := fun (_ : System) r => localCNF r) id' (local_poly.comp (snd S encRow))
  exact check.ite ((optionSome C).comp all) (const none)

theorem solveRows_poly : ComputableInPolyTime solveRows S (encOption B) := by
  let run := optionElimWithInput (body := fun (_ : System) f => Orientation.decideHorn f)
    compile_poly (const none) (Orientation.decideHorn_poly.comp (snd S C))
  exact run.of_enc_eq (fun p => by cases h : compile p <;> simp [solveRows,h])

end CanonicalResidual.ModThreeDense.PairMasks.Prime
