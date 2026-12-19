import ResidualNAEQuadraticCliqueSymmetricPairUniformBank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 350000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Q := encPair U U
private abbrev D := encPair U encBank
private abbrev V := Nat × Nat

private theorem prefix_poly (s : Spin) :
    ComputableInPolyTime (fun xs : List (List Spin) => xs.map (s::·)) encWords encWords :=
  map (cons' (const (encOut := encSpin) s) (id' (encIn := encWord)))

private theorem expanded_poly : ComputableInPolyTime expandBank encBank encBank := by
  let full := fst encWords encWords
  let reps := snd encWords encWords
  let a := (prefix_poly 0).comp full
  let b := (prefix_poly 1).comp full
  let c := (prefix_poly 2).comp full
  let d := (prefix_poly 0).comp reps
  exact (listAppend' (listAppend' a b) c).prod (listAppend' d b)

private theorem bank_step_poly : ComputableInPolyTime (fun p : Nat × Bank => bankStep p.1 p.2) D encBank := by
  let b := snd U encBank
  let amount := unary_mul' (const 3) ((length_list encWord).comp b.fst')
  exact ite_decide (unary_le' amount (fst U encBank)) (expanded_poly.comp b) b

theorem bank_run_poly : ComputableInPolyTime (fun q : V => bankRun q.1 q.2) Q encBank := by
  let n : PolyBounded (fun p : V => (Q p).length) (fun p => (Q p).length) := PolyBounded.self
  let bits := n.mul (.const 9)
  let rows := ((PolyBounded.const 2).mul bits).add (.const 1)
  have cap : PolyBounded (fun p : V => (Q p).length) (fun p => bankCap (Q p).length) :=
    ((PolyBounded.const 3).mul (n.mul rows)).add (.const 1)
  let update := bank_step_poly.comp ((fst Q encBank).fst'.prod (snd Q encBank))
  refine iterateWith (par := id) (step := fun (p : V) b => bankStep p.1 b) id'
    (snd U U) (const bankStart) update cap ?_
  intro p i hi
  have left : p.1 ≤ (Q p).length := by
    simpa only [encUnary_apply,List.length_replicate] using length_le_encPair_left U U p
  have right : p.2 ≤ (Q p).length := by
    simpa only [encUnary_apply,List.length_replicate] using length_le_encPair_right U U p
  have positive : 1 ≤ (Q p).length := by rw [length_encPair]; omega
  exact bank_storage p.1 i _ left positive (hi.trans right)

theorem codes_poly : ComputableInPolyTime (fun p : V => codes p.1 p.2) Q (encOption encWords) := by
  let exponent := snd U U
  let amount := binary_pow' (const (encOut := N) 3) exponent
  let cap := unary_to_binary.comp (fst U U)
  let use := (optionSome encWords).comp bank_run_poly.snd'
  exact ite_decide (binary_le' amount cap) use (const none)

#print axioms bank_run_poly
#print axioms codes_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
