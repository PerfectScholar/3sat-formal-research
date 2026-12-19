import ResidualContextGroundSeparatorUnits
import ResidualContextGroundSeparatorFeedbackControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Units.Control

open Cslib.Logic.PL PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] Separator.side Separator.packets Feedback.compressAt Factor.ground

def source (sign : Bool) : Mixed := ([ContextGround.pinRow (0,sign)],[])

private def saved (sign carried : Bool) : Clause Nat := if carried then [(0,sign)] else []

private def staged (sign carried : Bool) : Mixed := render (source sign) (saved sign carried)

private theorem staged_admits (sign carried bit : Bool) : Admits (staged sign carried,0) bit ↔ bit = sign := by
  constructor
  · rintro ⟨a,h₁,h₂,value⟩
    have old := ((render_exact (source sign) (saved sign carried) a).mp ⟨h₁,h₂⟩).1.1
      (ContextGround.pinRow (0,sign)) List.mem_cons_self
    exact value.symm.trans ((ContextGround.pin_row_exact (0,sign) a).mp old)
  · intro sameBit
    subst bit
    let a : Nat → Bool := fun _ => sign
    have old : Model (source sign) a := by
      refine ⟨?_,rfl⟩
      intro e he
      have same : e = ContextGround.pinRow (0,sign) := List.mem_singleton.mp he
      rw [same,ContextGround.pin_row_exact]
    have held : ∀ l ∈ saved sign carried,a l.1 = l.2 := by
      cases carried <;> simp [saved,a]
    have next := (render_exact ..).mpr ⟨old,held⟩
    exact ⟨a,next.1,next.2,rfl⟩

private theorem staged_reply (rank cap held width : Nat) (sign carried bit : Bool) :
    side rank cap held width 0 [staged sign carried] bit = some (bit == sign) := by
  have allAff : (groundPin 0 bit (staged sign carried)).1.all
      (fun e => Decidable.decide (e.vars.length ≤ 2)) = true := by
    cases sign <;> cases carried <;> cases bit <;> decide +kernel
  have allOrd : (groundPin 0 bit (staged sign carried)).2.all AffineBinaryAbsorption.binary = true := by
    cases sign <;> cases carried <;> cases bit <;> decide +kernel
  obtain ⟨ans,hit⟩ := singleton_side_decides_of_narrow (rank := rank) (cap := cap) (held := held)
    (width := width) (fun e used => of_decide_eq_true (List.all_eq_true.mp allAff e used))
    (fun row used => of_decide_eq_true (List.all_eq_true.mp allOrd row used))
  refine hit.trans (congrArg some (Bool.eq_iff_iff.mpr ?_))
  exact (singleton_side_exact hit).trans ((staged_admits sign carried bit).trans beq_iff_eq.symm)

private theorem staged_packets (sign carried : Bool) : packets (staged sign carried,0) = [staged sign carried] := by
  cases sign <;> cases carried <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem staged_offer (rank cap held width : Nat) (sign carried : Bool) :
    observe rank cap held width (staged sign carried,0) = [(0,sign)] := by
  rw [observe]
  change emit 0 (side rank cap held width 0 (packets (staged sign carried,0)) false,
    side rank cap held width 0 (packets (staged sign carried,0)) true) = _
  rw [staged_packets,staged_reply,staged_reply]
  cases sign <;> rfl

private theorem next_one (rank cap held width : Nat) (sign carried : Bool) :
    advance rank cap held width (source sign) (saved sign carried) = [(0,sign)] := by
  have names : Split.candidates (source sign) = [0] := by cases sign <;> decide +kernel
  have single : offers rank cap held width (source sign) (saved sign carried) = [(0,sign)] := by
    rw [offers,scanOffers,names,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact staged_offer rank cap held width sign carried
  rw [advance,single,catalog,names]
  cases sign <;> cases carried <;> rfl

theorem sign_recorded (rank cap held width : Nat) (sign : Bool) :
    run rank cap held width (source sign) = [(0,sign)] := by
  have number : fuel (source sign) = 2 := by cases sign <;> decide +kernel
  rw [run_eq_close,close,number,round_succ,round_succ]
  change advance rank cap held width (source sign)
    (advance rank cap held width (source sign) (saved sign false)) = [(0,sign)]
  rw [next_one rank cap held width sign false]
  exact next_one rank cap held width sign true

theorem sign_render_grows (rank cap held width : Nat) (sign : Bool) :
    Closure.bits (render (source sign) (run rank cap held width (source sign))) > Closure.bits (source sign) := by
  rw [sign_recorded]
  cases sign <;> decide +kernel

theorem sign_rewrite_declined_by_size (rank cap held width : Nat) (sign : Bool) :
    Closure.smaller (source sign) (render (source sign) (run rank cap held width (source sign))) = none :=
  Closure.smaller_none.mpr (Nat.le_of_lt (sign_render_grows rank cap held width sign))

private def unitFrame (sign : Bool) : Mixed := ([],[[(0,sign)]])

theorem sign_cleanup (rank cap held width : Nat) (sign : Bool) :
    Closure.trial rank cap held width (render (source sign) (run rank cap held width (source sign)),0) =
      some (unitFrame sign) := by
  rw [sign_recorded]
  change Closure.trial rank cap held width (staged sign true,0) = _
  have summarized : compressAt rank cap held width (staged sign true,0) = unitFrame sign := by
    rw [Feedback.compressAt,staged_packets]
    simp only [List.map_cons,List.map_nil,Feedback.replacement,Feedback.report,staged_reply]
    cases sign <;> rfl
  have ground : Factor.ground (unitFrame sign) = unitFrame sign := by
    cases sign <;> apply beq_iff_eq.mp <;> decide +kernel
  have shrinks : Closure.bits (unitFrame sign) < Closure.bits (staged sign true) := by
    cases sign <;> decide +kernel
  rw [Closure.trial,summarized,ground]
  simp only [Closure.smaller,shrinks,ite_true,Option.orElse_some]

private theorem prior_low_rejected (rank cap held width : Nat) :
    side rank cap held width 0 (packets (Feedback.Control.decoded true,0)) false = some false := by
  let p := Feedback.Control.gadget true
  have affine : AffineWidthTwo.Narrow (groundPin 0 false p).1 := by
    have check : (groundPin 0 false p).1.all (fun e => Decidable.decide (e.vars.length ≤ 2)) = true := by
      decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp check e he)
  have binary : ProjectedPins.Binary (groundPin 0 false p).2 := by
    have check : (groundPin 0 false p).2.all AffineBinaryAbsorption.binary = true := by decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp check e he)
  have forbidden : ¬ Admits (p,0) false := by
    rintro ⟨a,hb,hc,hv⟩
    have parity := hb (AffineCertificate.equation Feedback.Control.gate) List.mem_cons_self
    change a 0 + (a 1 + (a 2 + 0)) = false at parity
    change a 0 = false at hv
    have eval := (CNF.eval_eq_true_iff _ _).mp hc
    have pos := eval [(1,true),(2,true)] List.mem_cons_self
    have neg := eval [(1,false),(2,false)] (by simp [p,Feedback.Control.gadget])
    simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true] at pos neg
    cases x : a 1 <;> cases y : a 2 <;> simp_all [Bool.add_eq_xor]
  obtain ⟨answer,hit⟩ := singleton_side_decides_of_narrow (rank := rank) (cap := cap) (held := held)
    (width := width) affine binary
  have bad : side rank cap held width 0 [p] false = some false := by
    cases answer
    · exact hit
    · exact (forbidden ((singleton_side_exact hit).mp rfl)).elim
  rw [Separator.side] at bad ⊢
  obtain ⟨block,used,marks⟩ := (Factor.collect_false ..).mp bad
  obtain ⟨parent,atP,piece⟩ := List.mem_flatMap.mp used
  have same := List.mem_singleton.mp atP
  subst parent
  have hp : p ∈ packets (Feedback.Control.decoded true,0) := by decide +kernel
  exact (Factor.collect_false ..).mpr ⟨block,List.mem_flatMap.mpr ⟨p,hp,piece⟩,marks⟩

theorem inconclusive_cut_still_records (rank cap held width : Nat) :
    Separator.tryAt rank cap held width (Feedback.Control.decoded true,0) = none ∧
      (0,true) ∈ run rank cap held width (Feedback.Control.decoded true) := by
  refine ⟨Feedback.Control.previous_cut_declines rank cap held width,?_⟩
  rw [run_eq_close]
  apply close_keeps_first_offer
  have supported : (0 : Nat) ∈ Split.candidates (Feedback.Control.decoded true) := by decide +kernel
  have unchanged : render (Feedback.Control.decoded true) [] = Feedback.Control.decoded true := by
    apply beq_iff_eq.mp
    decide +kernel
  apply List.mem_flatMap.mpr
  refine ⟨0,supported,?_⟩
  apply observe_mem.mpr
  rw [unchanged]
  exact ⟨rfl,prior_low_rejected rank cap held width⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Units.Control
