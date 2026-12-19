import ResidualContextGroundSeparatorPairQuotient
import ResidualContextGroundSeparatorPairControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Control

open Cslib.Logic.PL PhaseJoin ProjectionWidth

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] Raw.decode Pair.observe Quotient.run Quotient.evidence

theorem raw_edge_found (rank cap held width : Nat) (flip : Bool) :
    (0,1,flip) ∈ (evidence rank cap held width (Raw.decode (Pair.Control.formula flip))).2 := by
  rw [Pair.Control.raw_decode]
  apply edge_of_linked (p := (0,1))
  · cases flip <;> decide +kernel
  · change linked (0,1) (Pair.observe rank cap held width (Pair.Control.query flip)) flip = true
    rw [Pair.Control.records_pair]
    cases flip <;> rfl

theorem raw_names_contract (rank cap held width : Nat) (flip : Bool) :
    (Split.candidates (run rank cap held width (Raw.decode (Pair.Control.formula flip)))).length < 6 := by
  have six : (Split.candidates (Raw.decode (Pair.Control.formula flip))).length = 6 := by
    rw [Pair.Control.raw_decode]
    cases flip <;> decide +kernel
  rw [← six]
  exact run_strict (raw_edge_found rank cap held width flip)

theorem raw_ports_merged (rank cap held width : Nat) (flip : Bool) :
    let m := (prepare rank cap held width (Raw.decode (Pair.Control.formula flip))).2
    (CommonQuotient.lookup m 0).1 = (CommonQuotient.lookup m 1).1 := by
  let s := Raw.decode (Pair.Control.formula flip)
  have edge := raw_edge_found rank cap held width flip
  obtain ⟨left,right,_⟩ := edges_active edge
  change (CommonQuotient.lookup (table s (evidence rank cap held width s).2) 0).1 =
    (CommonQuotient.lookup (table s (evidence rank cap held width s).2) 1).1
  rw [table_at left,table_at right]
  exact HornPair.same_representative edge (candidate_incidence.mp left)

theorem raw_recovered_relation (rank cap held width : Nat) (flip : Bool) (vals : Clause Nat)
    (model : Feedback.Units.Model (run rank cap held width (Raw.decode (Pair.Control.formula flip))) (writtenValue vals)) :
    let a := writtenValue (recover (prepare rank cap held width (Raw.decode (Pair.Control.formula flip))).2 vals)
    (a 0 ^^ a 1) = flip := by
  exact edges_sound (raw_edge_found rank cap held width flip) (recover_model rank cap held width _ vals model)

theorem lone_denial_keeps_clause :
    summarize [((0,1),[deny (0,1) (false,true)])] = ([deny (0,1) (false,true)],[]) := rfl

def echo : Mixed := ([AffineCertificate.equation (0,1,2,false)], [[(0,true),(1,false)]])

theorem affine_occurrences_cancel (flip : Bool) :
    applyTable [(0,0,false),(1,0,flip)] echo =
      (if flip then ([⟨[2],true⟩],[[(0,true)]]) else ([⟨[2],false⟩],[])) := by
  cases flip <;> apply beq_iff_eq.mp <;> decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Control
