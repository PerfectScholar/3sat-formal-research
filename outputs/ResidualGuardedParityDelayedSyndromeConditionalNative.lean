import ResidualGuardedParityDelayedSyndromeConditional
import ResidualGuardedParityDelayedSyndromeLearningNative

/-! Fixed group size plus one unary phase has a polynomial binary-machine certificate. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Conditional

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)
open SignatureImage (encBlock encBody)

private abbrev Block := Equations × Body

set_option maxHeartbeats 1200000

theorem phases_count (G : Equations) (fs : Body) :
    (phases G fs).length = 2*(XORSAT.labels (Learning.vocabulary G fs)).length := by
  unfold phases
  generalize XORSAT.labels (Learning.vocabulary G fs) = names
  induction names with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2 + 2*vs.length = 2*(vs.length+1)
    omega

private theorem phases_poly : ComputableInPolyTime (fun p : Block => phases p.1 p.2) encBlock encSystem := by
  let one : ComputableInPolyTime (fun v : Nat => [v]) encNat encNames := cons' id' (const [])
  let names := AffineRows.labels_poly.comp Learning.vocabulary_poly
  have test : ComputableInPolyTime (fun p : Block × Nat => AffineWidthTwo.alternatives [p.2])
      (encPair encBlock encNat) encSystem :=
    AffineWidthTwo.alternatives_poly.comp (one.comp (snd encBlock encNat))
  exact flatMapWithInput names test

theorem denies_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block × Eqn => denies k p.1.1 p.1.2 p.2)
      (encPair encBlock encEqn) encBool := by
  let input := fst encBlock encEqn
  let old := input.fst'
  let body := input.snd'
  let pin := snd encBlock encEqn
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp ((Learning.guard_poly k).comp ((cons' pin old).prod body)))

theorem guard_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block => guard k p.1 p.2) encBlock encSystem := by
  have bad := filterWithInput (test := fun p e => denies k p.1 p.2 e) phases_poly (denies_poly k)
  exact listAppend' (fst encSystem encBody) ((map AffineWidthTwo.negate_poly).comp bad)

theorem probe_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block => probe k p.1 p.2) encBlock (encOption encBool) :=
  Target.probe_poly.comp ((guard_poly k).prod (snd encSystem encBody))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Conditional

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Conditional.probe_poly
