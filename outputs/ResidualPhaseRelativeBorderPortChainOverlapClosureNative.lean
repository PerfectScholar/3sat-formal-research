import ResidualPhaseRelativeBorderPortChainOverlapClosure

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000

theorem saturate_poly {extra : Tables → Tables}
    (extraPoly : ComputableInPolyTime extra encodeTables encodeTables)
    (sub : ∀ f, MixedClosure.Below (extra f) f) :
    ComputableInPolyTime (saturate extra) encodeTables encodeTables :=
  (iterate_spec MixedClosure.volume_poly id' (extraPoly.comp MixedClosure.step_poly)
    (fun f _ g => (encodeTables g).length≤(encodeTables f).length)
    (fun _ => le_rfl)
    (fun _ _ g _ h => (MixedClosure.below_bits (round_below sub g)).trans h)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem reduced_poly : ComputableInPolyTime reduced encodeTables encodeTables :=
  saturate_poly ScopeConjunction.refineTables_poly ScopeConjunction.refine_below

theorem joined_poly : ComputableInPolyTime joined encodeTables encodeTables :=
  saturate_poly Overlap.refine_poly Overlap.refine_below

theorem decideTables_poly : ComputableInPolyTime decideTables encodeTables (encOption encBool) :=
  MixedClosure.inspect_poly.comp reduced_poly

attribute [local irreducible] decideTables

theorem solve_poly : ComputableInPolyTime solve encodeNet (encOption encBool) := by
  have probe := decideTables_poly.comp BinaryExact.unlifted_poly
  have yes := (optionSome encBool).comp (snd encodeNet encBool)
  have branch := probe.optionElimWithInput (body := fun _ b => some b) ScopeConjunction.solve_poly yes
  have route : ComputableInPolyTime (fun net : Network =>
      match decideTables (BinaryExact.unlifted net) with
      | some b => some b
      | none => ScopeConjunction.solve net) encodeNet (encOption encBool) :=
    branch.of_enc_eq (fun net => by cases h : decideTables (BinaryExact.unlifted net) <;> simp [h])
  exact narrow_poly.ite route (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption
