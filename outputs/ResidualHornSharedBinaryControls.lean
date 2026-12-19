import ResidualHornSharedBinaryNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedBinary

open Cslib.Logic.PL
open SharedClosure (Blocks boardModel shared eligible ask ask_exact localModel)
open ConsequenceClosure (mem_shortWords)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

private def oddPair : Mixed := ([⟨[0,1],true⟩],[])
private def noDouble : Mixed := ([],[[(0,false),(1,false)]])
private def signedPair : Blocks := [oddPair,noDouble]

theorem signed_pair_control :
    SharedClosure.solve 1 signedPair = none ∧
    [(0,true),(1,true)] ∈ frame 1 (signedPair,shared signedPair) ∧
    [(0,false),(1,false)] ∈ frame 1 (signedPair,shared signedPair) ∧
    run 1 signedPair = some true := by
  decide +kernel

private def gate : Mixed := ([],[[(0,false),(1,false),(2,true)]])
private def unit (v : Nat) (bit : Bool) : Mixed := ([],[[(v,bit)]])
private def hornContradiction : Blocks := [gate,unit 0 true,unit 1 true,unit 2 false]

theorem meet_only_control :
    solve 1 hornContradiction = none ∧
    SharedClosure.solve 1 hornContradiction = some false ∧ run 1 hornContradiction = some false := by
  decide +kernel

private def parity (rhs : Bool) : Mixed := ([⟨[0,1,2],rhs⟩],[])
private def triple (rhs : Bool) : Blocks := [parity rhs,unit 0 false,unit 1 false,unit 2 false]

private theorem parity_model (rhs : Bool) (a : Nat → Bool) :
    MixedHolds (parity rhs) a ↔ (a 0 ^^ (a 1 ^^ a 2)) = rhs := by
  change (AffineSystem.Holds [⟨[0,1,2],rhs⟩] a ∧ true = true) ↔ _
  simp [AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor]

private def toggle (a : Nat → Bool) (i v : Nat) : Bool := if v = i then !a v else a v

private theorem toggle_parity (a : Nat → Bool) {i : Nat} (hi : i ∈ [0,1,2]) :
    (toggle a i 0 ^^ (toggle a i 1 ^^ toggle a i 2)) = !(a 0 ^^ (a 1 ^^ a 2)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl <;>
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> simp [toggle,h0,h1,h2]

private theorem missing_read {pins : Clause Nat} (short : pins.length ≤ 2) :
    ∃ i ∈ [0,1,2], i ∉ pins.map Prod.fst := by
  by_contra! every
  have small : (pins.map Prod.fst).toFinset.card ≤ 2 :=
    (List.toFinset_card_le (pins.map Prod.fst)).trans (by simpa using short)
  have sub : ({0,1,2} : Finset Nat) ⊆ (pins.map Prod.fst).toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (every v (by simpa using hv))
  have large : 3 ≤ (pins.map Prod.fst).toFinset.card :=
    (show 3 ≤ ({0,1,2} : Finset Nat).card by decide).trans (Finset.card_le_card sub)
  omega

private theorem opposite_model {pins : Clause Nat} (short : pins.length ≤ 2) {rhs : Bool}
    (model : localModel (parity rhs) pins) : localModel (parity (!rhs)) pins := by
  obtain ⟨a,ha,hpins⟩ := model
  obtain ⟨i,hi,absent⟩ := missing_read short
  refine ⟨toggle a i,(parity_model ..).mpr ((toggle_parity a hi).trans
    (congrArg Bool.not ((parity_model ..).mp ha))),?_⟩
  intro l hl
  have ne : l.1 ≠ i := fun h => absent (h ▸ List.mem_map_of_mem hl)
  simpa [toggle,ne] using hpins l hl

theorem pair_queries_blind_to_ternary_parity {pins : Clause Nat} (short : pins.length ≤ 2) :
    ask 1 (parity false) pins = ask 1 (parity true) pins := by
  rw [Bool.eq_iff_iff,ask_exact (by decide : eligible 1 (parity false) = true),
    ask_exact (by decide : eligible 1 (parity true) = true)]
  exact ⟨opposite_model short,opposite_model short⟩

theorem parity_envelopes_identical (s : Names) :
    envelope 1 (parity false) s = envelope 1 (parity true) s := by
  unfold envelope
  congr 1
  apply List.filter_congr
  intro pins hp
  rw [pair_queries_blind_to_ternary_parity (mem_shortWords.mp hp).1]

theorem ternary_parity_limit :
    shared (triple false) = shared (triple true) ∧
    frame 1 (triple false,shared (triple false)) = frame 1 (triple true,shared (triple true)) ∧
    run 1 (triple false) = some true ∧ run 1 (triple true) = none ∧
    ¬ ∃ a, boardModel (triple true) a := by
  have same : shared (triple false) = shared (triple true) := by decide +kernel
  refine ⟨same,?_,by decide +kernel,by decide +kernel,?_⟩
  · rw [same]
    simp only [frame,triple,List.flatMap_cons,parity_envelopes_identical]
  · rintro ⟨a,ha⟩
    have h0 : a 0 = false := by
      have h := (ha (unit 0 false) (by simp [triple])).2
      simpa [unit,CNF.eval_cons,Clause.eval_cons,Literal.eval] using h
    have h1 : a 1 = false := by
      have h := (ha (unit 1 false) (by simp [triple])).2
      simpa [unit,CNF.eval_cons,Clause.eval_cons,Literal.eval] using h
    have h2 : a 2 = false := by
      have h := (ha (unit 2 false) (by simp [triple])).2
      simpa [unit,CNF.eval_cons,Clause.eval_cons,Literal.eval] using h
    have impossible := (parity_model true a).mp (ha (parity true) (by simp [triple]))
    simp [h0,h1,h2] at impossible

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedBinary
