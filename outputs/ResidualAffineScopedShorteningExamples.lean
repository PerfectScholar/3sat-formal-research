import ResidualAffineScopedShortening

/-! One charge removes the last clause, the other leaves a binary condition. -/
namespace CanonicalResidual.AffineScopedShortening.Examples

open Cslib.Logic.PL Cslib.Complexity

private def gates (b : Bool) : List AffineCertificate.Gate :=
  [(0,3,4,b),(1,4,5,false),(2,3,5,false)]

private def tail : Clause Nat := [(0,true),(1,true),(2,true)]

def source (b : Bool) : CNF Nat := (gates b).flatMap AffineCertificate.rows ++ [tail]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem no_pin_or_signed_pair (b : Bool) :
    ComponentCutAffineQuotient.report (source b) = (true,[]) := by
  cases b <;> decide +kernel

theorem hidden_odd_removes_all :
    (prepare (source true)).1 = true ∧ (prepare (source true)).2.2 = [] := by
  decide +kernel

theorem hidden_even_leaves_binary :
    (prepare (source false)).1 = true ∧ (prepare (source false)).2.2 = [[(0,true),(1,true)]] := by
  decide +kernel

private def smaller (b : Bool) (i : Nat) : CNF Nat :=
  ((gates b).eraseIdx i).flatMap AffineCertificate.rows ++ [tail]

theorem every_gate_needed (b : Bool) :
    (List.range 3).all (fun i =>
      ((batch (AffineCertificate.extract (smaller b i),jobs (smaller b i))).2.filter
        (fun q => q.1 == (0,1,2))).isEmpty) = true := by
  cases b <;> decide +kernel

theorem fano_unchanged :
    (prepare NAE.fano).1 = true ∧ (prepare NAE.fano).2.2 = NAE.fano := by
  decide +kernel

end CanonicalResidual.AffineScopedShortening.Examples
