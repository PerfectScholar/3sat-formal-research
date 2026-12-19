import ResidualConditionalPairParityTransferNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 5400000

def masked (x y z k : Nat) (rhs : Bool) : CNF Nat :=
  [[(x,true),(y,true),(k,true)],[(k,false),(z,rhs)],
   [(x,true),(y,false),(k+1,true)],[(k+1,false),(z,!rhs)],
   [(x,false),(y,true),(k+2,true)],[(k+2,false),(z,!rhs)],
   [(x,false),(y,false),(k+3,true)],[(k+3,false),(z,rhs)]]

theorem masked_support {f : CNF Nat} {x y z k : Nat} {rhs : Bool}
    (fresh : z < k) (kept : masked x y z k rhs ⊆ f) : RelaySupport f x y z rhs := by
  intro a b c wrong
  let w := k + 2 * a.toNat + b.toNat
  have large : z < w := by dsimp [w]; omega
  refine ⟨w,large,kept ?_,kept ?_⟩ <;>
    cases a <;> cases b <;> cases c <;> cases rhs <;>
    simp [masked,w,Nat.add_assoc] at wrong ⊢

def oneGate : CNF Nat := masked 0 1 2 3 false

def gateAssignment (x y z : Bool) (v : Nat) : Bool :=
  if v = 0 then x else if v = 1 then y else if v = 2 then z
  else if v = 3 ∨ v = 6 then !z else z

theorem gate_lift (x y z : Bool) (ok : (x ^^ (y ^^ z)) = false) :
    oneGate.eval (gateAssignment x y z) = true := by
  cases x <;> cases y <;> cases z <;>
    simp [oneGate,masked,gateAssignment,CNF.eval_cons,Clause.eval_cons,Literal.eval] at ok ⊢

theorem every_public_pair_extends (a b : Bool) :
    (∃ x : Assignment,oneGate.eval x = true ∧ x 0 = a ∧ x 1 = b) ∧
    (∃ x : Assignment,oneGate.eval x = true ∧ x 0 = a ∧ x 2 = b) ∧
    (∃ x : Assignment,oneGate.eval x = true ∧ x 1 = a ∧ x 2 = b) := by
  refine ⟨⟨gateAssignment a b (a ^^ b),gate_lift _ _ _ (?_),rfl,rfl⟩,
    ⟨gateAssignment a (a ^^ b) b,gate_lift _ _ _ (?_),rfl,rfl⟩,
    ⟨gateAssignment (a ^^ b) a b,gate_lift _ _ _ (?_),rfl,rfl⟩⟩ <;>
      cases a <;> cases b <;> rfl

theorem oneGate_not_syntactic : AffineCertificate.extract oneGate = [] := by
  decide +kernel

def singleQuery : Query := ([],oneGate)

theorem oneGate_parity_learned : ternaryRow 0 ((1,2),false) ∈ harvest singleQuery := by
  apply harvest_of_relay_support (q := singleQuery) (x := 0) (y := 1) (z := 2) <;>
    first | decide +kernel | exact masked_support (k := 3) (by decide) (fun _ h => h)

def circuit (last : Bool) : CNF Nat :=
  masked 0 1 2 6 false ++ masked 0 3 4 10 false ++
    masked 1 3 5 14 false ++ masked 2 4 5 18 last

def circuitQuery (last : Bool) : Query := ([],circuit last)

theorem circuit_not_syntactic (last : Bool) :
    AffineCertificate.extract (circuit last) = [] := by
  cases last <;> decide +kernel

theorem circuit_row_zero (last : Bool) : ternaryRow 0 ((1,2),false) ∈ harvest (circuitQuery last) := by
  refine harvest_of_relay_support (q := circuitQuery last) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · exact masked_support (k := 6) (by decide) (fun r h => by simp [circuitQuery,circuit,h])

theorem circuit_row_one (last : Bool) : ternaryRow 0 ((3,4),false) ∈ harvest (circuitQuery last) := by
  refine harvest_of_relay_support (q := circuitQuery last) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · exact masked_support (k := 10) (by decide) (fun r h => by simp [circuitQuery,circuit,h])

theorem circuit_row_two (last : Bool) : ternaryRow 1 ((3,5),false) ∈ harvest (circuitQuery last) := by
  refine harvest_of_relay_support (q := circuitQuery last) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · exact masked_support (k := 14) (by decide) (fun r h => by simp [circuitQuery,circuit,h])

theorem circuit_row_three (last : Bool) : ternaryRow 2 ((4,5),last) ∈ harvest (circuitQuery last) := by
  refine harvest_of_relay_support (q := circuitQuery last) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · cases last <;> decide +kernel
  · exact masked_support (k := 18) (by decide) (fun r h => by simp [circuitQuery,circuit,h])

theorem odd_circuit_chart_conflict : ¬ XORSAT.Satisfiable (strengthen (circuitQuery true)).1 := by
  rintro ⟨a,model⟩
  have support := (AffineRelativeBasis.holds_append ..).mp model |>.1
  have e0 := support _ (circuit_row_zero true)
  have e1 := support _ (circuit_row_one true)
  have e2 := support _ (circuit_row_two true)
  have e3 := support _ (circuit_row_three true)
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;> cases h5 : a 5 <;>
      simp [ternaryRow,AffineEquation.Holds,Bool.zero_eq_false,Bool.add_eq_xor,h0,h1,h2,h3,h4,h5] at e0 e1 e2 e3

theorem odd_circuit_refuted : Ternary.decide (circuitQuery true) = some false :=
  decide_of_affine_conflict odd_circuit_chart_conflict

theorem odd_circuit_raw_refuted : Ternary.run (circuit true) = some false :=
  run_of_new_answer odd_circuit_refuted

def evenWitness (v : Nat) : Bool := [6,9,10,13,14,17,18,21].contains v

theorem even_circuit_model : (circuit false).Satisfiable := by
  refine ⟨evenWitness,?_⟩
  decide +kernel

theorem even_circuit_installs_consistent_board :
    XORSAT.Satisfiable (strengthen (circuitQuery false)).1 := by
  obtain ⟨a,model⟩ := even_circuit_model
  have original : AffineUnitPropagation.Holds (circuitQuery false) a :=
    ⟨by simp [circuitQuery,AffineSystem.Holds],model⟩
  exact ⟨a,((strengthen_exact _ a).mpr original).1⟩

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Controls
