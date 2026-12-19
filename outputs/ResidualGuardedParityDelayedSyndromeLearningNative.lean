import ResidualGuardedParityDelayedSyndromeLearning
import ResidualGuardedParityDelayedSyndromeClustersNative

/-! Polynomial binary certificates for affine learning with a fixed cluster width. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Learning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)
open SignatureImage (encBlock encBody)

private abbrev factorEncoding := SignatureImage.encFactor
private abbrev encParam := encPair encBlock encSystem
private abbrev Block := Equations × Body

set_option maxHeartbeats 1200000

theorem learns_poly (k : Nat) :
    ComputableInPolyTime (fun p : (Equations × Body) × Eqn => learns k p.1.1 p.1.2 p.2)
      (encPair encBlock encEqn) encBool :=
  bool_not.comp ((Clusters.supported_poly k).comp
    ((fst encBlock encEqn).prod (cons' (AffineWidthTwo.negate_poly.comp (snd encBlock encEqn)) (const []))))

private theorem optionRows_poly :
    ComputableInPolyTime (fun f : Factor => f.2.flatten) factorEncoding encSystem := by
  have scan := flatMapWithInput (f := fun (_ : Factor) F => F) (snd encNames (encList encSystem))
    (snd factorEncoding encSystem)
  exact scan.of_enc_eq (fun _ => congrArg encSystem List.flatten_eq_flatMap)

theorem vocabulary_poly : ComputableInPolyTime (fun p : Block => vocabulary p.1 p.2) encBlock encSystem := by
  have rows := flatMapWithInput (f := fun (_ : Block) f => f.2.flatten)
    (snd encSystem encBody) (optionRows_poly.comp (snd encBlock factorEncoding))
  exact listAppend' (fst encSystem encBody) rows

theorem pool_poly : ComputableInPolyTime (fun p : Block => pool p.1 p.2) encBlock encSystem :=
  AffineWidthTwo.candidates_poly.comp vocabulary_poly

theorem pool_count (G : Equations) (fs : Body) :
    (pool G fs).length = 2 * (1+(XORSAT.labels (vocabulary G fs)).length+(XORSAT.labels (vocabulary G fs)).length^2) :=
  AffineWidthTwo.candidates_count (vocabulary G fs)

private theorem advance_poly (k : Nat) :
    ComputableInPolyTime (fun p : (Block × Equations) × Equations =>
      advance k p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair encParam encSystem) encSystem := by
  let env := encPair encParam encSystem
  let arg := fst env encEqn
  let e := snd env encEqn
  let shared := arg.fst'.fst'.fst'
  let body := arg.fst'.fst'.snd'
  let current := arg.snd'
  let next := (learns_poly k).comp (((listAppend' shared current).prod body).prod e)
  have test : ComputableInPolyTime
      (fun p : ((Block × Equations) × Equations) × Eqn =>
        p.1.2.contains p.2 || learns k (p.1.1.1.1++p.1.2) p.1.1.1.2 p.2)
      (encPair env encEqn) encBool := bool_or' (contains current e) next
  exact filterWithInput (fst encParam encSystem).snd' test

private theorem iterate_length (k : Nat) (p : Block × Equations) (i : Nat) :
    (encSystem ((advance k p.1.1 p.1.2 p.2)^[i] [])).length ≤ (encSystem p.2).length := by
  apply length_encList_sublist encEqn
  cases i with
  | zero => exact List.nil_sublist _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact advance_sublist_pool ..

theorem close_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block => close k p.1 p.2) encBlock encSystem := by
  let args := (id' (encIn := encBlock)).prod pool_poly
  have compiled := iterateWith (step := fun p : Block × Equations => advance k p.1.1 p.1.2 p.2)
    args ((length_list encEqn).comp pool_poly) (const []) (advance_poly k)
    pool_poly.polyBounded_length (fun p i _ => iterate_length k (p,pool p.1 p.2) i)
  exact compiled.of_enc_eq (fun p => congrArg encSystem (close_eq_iterate k p.1 p.2))

theorem guard_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block => guard k p.1 p.2) encBlock encSystem :=
  listAppend' (fst encSystem encBody) (close_poly k)

theorem probe_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block => probe k p.1 p.2) encBlock (encOption encBool) :=
  Target.probe_poly.comp ((guard_poly k).prod (snd encSystem encBody))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Learning

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Learning.probe_poly
