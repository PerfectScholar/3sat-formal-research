import AffineConditionalSyndromeOccurrenceNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence

open Cslib Cslib.BitString Cslib.Logic.PL
open SpanQuotient (Mixed)

theorem large_binary_label : probeCap 1 [[(1099511627776, true)]] = some true := by
  decide +kernel

theorem unit_conflict : probeCap 1 [[(0,true)],[(0,false)]] = some false := by
  decide +kernel

theorem rejects_outside_language :
    probeCap 1 [[]] = some false ∧
      probeCap 1 [[(0,true),(1,true),(2,true),(3,true)]] = some false := by
  decide +kernel

theorem repeated_variable_uses_same_value :
    probeCap 1 [[(0,true),(0,false),(0,true)]] = some true := by
  decide +kernel

def doubled : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,true)]]

theorem doubled_cut_capacity : probeCap 6 doubled = none ∧ probeCap 7 doubled = some true := by
  decide +kernel

theorem doubled_closure_shape :
    let q := PairClosure.close (prepared doubled)
    q.1 = [false,false,false,false,false,false] ∧ q.2.1.length = 2 ∧
      q.2.1.all (fun p => p.2 == [q.1]) = true ∧ q.2.2 = [] := by
  decide +kernel

theorem regroup_zero {z : Bits} (a b : Options) (rs : Blocks)
    (zero : ofList z.length z = 0) :
    PairClosure.HasSum (z, [(a,b)], rs) ↔
      PairClosure.HasSum (z, [(a,[z]),(b,[z])], rs) := by
  change ofList z.length z ∈ choices z.length ([a,b] ++ rs) ↔
    ofList z.length z ∈ choices z.length
      (DensePair.unpack ([a,b].map fun w => (w,[z])) ++ rs)
  rw [choices_append, choices_append, neutral_pairs _ _ zero]

def regrouped (f : CNF Nat) : Mixed :=
  let q := PairClosure.close (prepared f)
  match q.2.1 with
  | [a,b] => (q.1, [(a.1,b.1)], q.2.2)
  | _ => q

theorem doubled_regrouped : PairClosure.solve 1 (regrouped doubled) = some true := by
  decide +kernel

def signedPair : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,true),(2,true)]]

theorem signed_pair_regrouped :
    probeCap 6 signedPair = none ∧ PairClosure.solve 1 (regrouped signedPair) = some true := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence
