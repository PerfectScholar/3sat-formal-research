import ResidualPhaseRectangleProjection

/-! Re-split an actual wide singleton projection, and distinguish products from correlated phases. -/
namespace CanonicalResidual.PhaseJoin.Rectangle.Fixture

open Cslib.Logic.PL

private def fan (n : Nat) : CNF Nat := (List.range n).flatMap fun i =>
  [[(0,true),(i+1,true)],[(0,false),(i+1,true)]]

private def projectedFan : Network := [Cofactor.Blocks.factor 1 (fan 6,[0])]

theorem direct_second_refused : Bucket.step 0 (projectedFan,1) = none := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem fan_splits : (normalize projectedFan).length = 6 ∧
    (normalize projectedFan).all (fun f => decide ((scope f).length = 1)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem fan_finishes : ((chain 0 projectedFan (List.range 6 |>.map (·+1))).map
    (fun net => eval net (fun _ => false))) = some true := by
  decide +kernel

private def alternative (x y : Nat) (b : Bool) : CNF Nat := [[(x,b),(y,b)],[(x,b)],[(y,b)]]

private def product : Factor := ([],[(alternative 1 2 false ++ alternative 3 4 false),
  (alternative 1 2 false ++ alternative 3 4 true),(alternative 1 2 true ++ alternative 3 4 false),
  (alternative 1 2 true ++ alternative 3 4 true)])

theorem product_has_no_shared_row :
    (product.2.headD []).filter (fun r => product.2.all (·.contains r)) = [] := by decide +kernel

theorem product_discovered : (children product).length = 2 := by decide +kernel

private def even : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,true,true),(true,false,true),(true,true,false)]

private def coord (s : Bool × Bool × Bool) (i : Fin 3) : Bool :=
  if i.val = 0 then s.1 else if i.val = 1 then s.2.1 else s.2.2

def parityFactor : Factor := ([],even.map (fun s => [[(0,s.1)],[(1,s.2.1)],[(2,s.2.2)]]))

theorem parity_pairwise_full : ∀ a b : Fin 3, a ≠ b → ∀ x y : Bool,
    even.any (fun s => (coord s a == x) && (coord s b == y)) = true := by decide +kernel

theorem parity_rejects_split : choose parityFactor = none := by decide +kernel

theorem parity_has_missing_recombination :
    (evalFactor (parts (parityFactor,[0])).1 (· == 0) &&
      evalFactor (parts (parityFactor,[0])).2 (· == 0)) = true ∧
    evalFactor parityFactor (· == 0) = false := by decide +kernel

end CanonicalResidual.PhaseJoin.Rectangle.Fixture

#print axioms CanonicalResidual.PhaseJoin.Rectangle.Fixture.fan_splits
#print axioms CanonicalResidual.PhaseJoin.Rectangle.Fixture.fan_finishes
#print axioms CanonicalResidual.PhaseJoin.Rectangle.Fixture.product_discovered
#print axioms CanonicalResidual.PhaseJoin.Rectangle.Fixture.parity_pairwise_full
#print axioms CanonicalResidual.PhaseJoin.Rectangle.Fixture.parity_has_missing_recombination
