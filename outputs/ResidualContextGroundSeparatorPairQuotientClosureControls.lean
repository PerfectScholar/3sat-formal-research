import ResidualContextGroundSeparatorPairQuotientClosure
import ResidualContextGroundSeparatorPairQuotientControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Closure.Control

open Cslib.Logic.PL PhaseJoin Function

set_option maxHeartbeats 1600000
attribute [local irreducible] Raw.decode Quotient.evidence Quotient.run Closure.step Closure.run

theorem raw_first_accepted (rank cap held width : Nat) (flip : Bool) :
    let s := Raw.decode (Pair.Control.formula flip)
    step rank cap held width s = some (Quotient.run rank cap held width s) := by
  let s := Raw.decode (Pair.Control.formula flip)
  change step rank cap held width s = some (Quotient.run rank cap held width s)
  cases h : step rank cap held width s with
  | some t => exact congrArg some (step_output h).1
  | none =>
    have edge := Quotient.Control.raw_edge_found rank cap held width flip
    change (0,1,flip) ∈ (Quotient.evidence rank cap held width s).2 at edge
    rw [step_none.mp h] at edge
    exact (List.not_mem_nil edge).elim

theorem raw_fixed_and_smaller (rank cap held width : Nat) (flip : Bool) :
    let s := Raw.decode (Pair.Control.formula flip)
    let t := run rank cap held width s
    (Quotient.evidence rank cap held width t).2 = [] ∧ fuel t < 6 := by
  let s := Raw.decode (Pair.Control.formula flip)
  change (Quotient.evidence rank cap held width (run rank cap held width s)).2 = [] ∧
    fuel (run rank cap held width s) < 6
  rw [run_eq_close]
  have original : fuel s = 6 := by
    change fuel (Raw.decode (Pair.Control.formula flip)) = 6
    rw [Pair.Control.raw_decode]
    cases flip <;> decide +kernel
  exact ⟨close_fixed rank cap held width s,original ▸ close_lt_of_first (raw_first_accepted rank cap held width flip)⟩

theorem ternary_already_fixed (rank cap held width : Nat) :
    run rank cap held width Pair.Control.singleParity = Pair.Control.singleParity ∧
      (Quotient.evidence rank cap held width Pair.Control.singleParity).2 = [] := by
  have no := fixed_of_no_denials (Pair.Control.ternary_hidden_from_pairs rank cap held width).1
  refine ⟨?_,step_none.mp no⟩
  rw [run_eq_close,close]
  exact Function.iterate_fixed (by
    unfold advance
    rw [no]
    rfl) _

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Closure.Control
