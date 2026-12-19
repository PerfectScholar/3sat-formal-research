import ResidualContextGroundSeparatorPair
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Control

open Cslib.Logic.PL PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] Raw.decode Pair.profile Pair.side Pair.packets Factor.ground Factor.collect

def firstGate : AffineCertificate.Gate := (0,2,3,false)
def secondGate (flip : Bool) : AffineCertificate.Gate := (1,4,5,flip)
def wires : CNF Nat := [[(2,false),(4,true)],[(2,true),(4,false)],[(3,false),(5,true)],[(3,true),(5,false)]]
def source (flip : Bool) : Mixed :=
  ([AffineCertificate.equation firstGate,AffineCertificate.equation (secondGate flip)],wires)
def formula (flip : Bool) : CNF Nat := AffineScopedImage.reify [firstGate,secondGate flip] wires
def query (flip : Bool) : Query := (source flip,(0,1))

theorem raw_width (flip : Bool) : ∀ c ∈ formula flip,c.length ≤ 3 := by
  have h : (formula flip).all (fun c => Decidable.decide (c.length ≤ 3)) = true := by cases flip <;> decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

theorem raw_decode (flip : Bool) : Raw.decode (formula flip) = source flip := by
  cases flip <;> apply beq_iff_eq.mp <;> decide +kernel

private def assign (flip x y : Bool) (v : Nat) : Bool :=
  if v = 0 then x ^^ y else if v = 1 then x ^^ y ^^ flip else if v = 2 ∨ v = 4 then x else y

private theorem assignment_model (flip x y : Bool) : Feedback.Units.Model (source flip) (assign flip x y) := by
  constructor
  · intro e used
    simp only [source,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    all_goals cases flip <;> cases x <;> cases y <;> rfl
  · cases flip <;> cases x <;> cases y <;> decide +kernel

private theorem wires_agree {a : Nat → Bool} {v w : Nat}
    (out : Clause.eval a [(v,false),(w,true)] = true) (back : Clause.eval a [(v,true),(w,false)] = true) :
    a v = a w := by
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true] at out back
  cases hv : a v <;> cases hw : a w <;> simp_all

theorem joint_relation (flip : Bool) (b : Bits) : Admits (query flip) b ↔ (b.1 ^^ b.2) = flip := by
  rcases b with ⟨left,right⟩
  constructor
  · rintro ⟨a,model,hleft,hright⟩
    have ordinary := (CNF.eval_eq_true_iff ..).mp model.2
    have x := wires_agree (ordinary [(2,false),(4,true)] (by simp [query,source,wires]))
      (ordinary [(2,true),(4,false)] (by simp [query,source,wires]))
    have y := wires_agree (ordinary [(3,false),(5,true)] (by simp [query,source,wires]))
      (ordinary [(3,true),(5,false)] (by simp [query,source,wires]))
    have g₀ := model.1 _ (show AffineCertificate.equation firstGate ∈ (source flip).1 from List.mem_cons_self)
    have g₁ := model.1 _ (show AffineCertificate.equation (secondGate flip) ∈ (source flip).1 from by simp [source])
    change a 0 + (a 2 + (a 3 + 0)) = false at g₀
    change a 1 + (a 4 + (a 5 + 0)) = flip at g₁
    change a 0 = left at hleft
    change a 1 = right at hright
    rw [hleft] at g₀
    rw [hright,←x,←y] at g₁
    cases left <;> cases right <;> cases hx : a 2 <;> cases hy : a 3 <;> simp_all [Bool.add_eq_xor]
  · intro legal
    refine ⟨assign flip left false,assignment_model flip left false,?_,?_⟩
    · simp [query,assign]
    · cases flip <;> cases left <;> cases right <;> simp_all [query,assign]

theorem each_value_extends (flip : Bool) (v : Nat) (used : v ∈ Split.candidates (source flip)) (b : Bool) :
    Separator.Admits (source flip,v) b := by
  have inventory : (Split.candidates (source flip)).all (fun v => Decidable.decide (v < 6)) = true := by
    cases flip <;> decide +kernel
  have small : v < 6 := of_decide_eq_true (List.all_eq_true.mp inventory v used)
  have model (x y : Bool) (agrees : assign flip x y v = b) : Separator.Admits (source flip,v) b :=
    ⟨assign flip x y,(assignment_model flip x y).1,(assignment_model flip x y).2,agrees⟩
  have which : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl
  · exact model b false (by simp [assign])
  · exact model (b ^^ flip) false (by cases flip <;> cases b <;> rfl)
  · exact model b false rfl
  · exact model false b rfl
  · exact model b false rfl
  · exact model false b rfl

theorem unary_empty (rank cap held width : Nat) (flip : Bool) :
    Feedback.Units.run rank cap held width (Raw.decode (formula flip)) = [] := by
  rw [raw_decode,Feedback.Units.run_eq_close]
  exact Feedback.Units.close_empty_of_two_sided rank cap held width _ (each_value_extends flip)

private theorem pair_reply (rank cap held width : Nat) (flip : Bool) (b : Bits) :
    side rank cap held width (0,1) (packets (query flip)) b = some ((b.1 ^^ b.2) == flip) := by
  let checked (p : Mixed) := (condition (0,1) b p).1.all (fun e => Decidable.decide (e.vars.length ≤ 2)) &&
    (condition (0,1) b p).2.all AffineBinaryAbsorption.binary
  have all : (packets (query flip)).all checked = true := by
    rcases b with ⟨left,right⟩
    cases flip <;> cases left <;> cases right <;> decide +kernel
  have fit : ∀ p ∈ packets (query flip), AffineWidthTwo.Narrow (condition (0,1) b p).1 ∧
      ProjectedPins.Binary (condition (0,1) b p).2 := by
    intro p used
    have spec := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all p used)
    exact ⟨fun e he => of_decide_eq_true (List.all_eq_true.mp spec.1 e he),
      fun c hc => of_decide_eq_true (List.all_eq_true.mp spec.2 c hc)⟩
  obtain ⟨ans,h⟩ := side_decides_of_narrow (rank := rank) (cap := cap) (held := held) (width := width)
    (q := query flip) (b := b) fit
  exact h.trans (congrArg some (Bool.eq_iff_iff.mpr ((side_exact h).trans
    ((joint_relation flip b).trans beq_iff_eq.symm))))

def wanted (flip : Bool) : CNF Nat :=
  if flip then [[(0,true),(1,true)],[(0,false),(1,false)]]
  else [[(0,true),(1,false)],[(0,false),(1,true)]]

theorem records_pair (rank cap held width : Nat) (flip : Bool) :
    observe rank cap held width (query flip) = wanted flip := by
  rw [observe,Pair.profile]
  change emit (0,1) (TwoCut.tabulate (side rank cap held width (0,1) (packets (query flip)))) = _
  simp only [TwoCut.tabulate,pair_reply]
  cases flip <;> rfl

theorem raw_pair_reaches_frame (rank cap held width : Nat) (flip : Bool) :
    wanted flip ⊆ (enrich rank cap held width (Raw.decode (formula flip))).2 := by
  intro r used
  rw [raw_decode,enrich]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(0,1),?_,?_⟩
  · cases flip <;> decide +kernel
  · change r ∈ observe rank cap held width (query flip)
    rwa [records_pair]

def singleParity : Mixed := ([AffineCertificate.equation (0,1,2,false)],[])

private theorem parity_all_pairs (p : TwoCut.Pins) (used : p ∈ orderedPairs (Split.candidates singleParity)) (b : Bits) :
    Admits (singleParity,p) b := by
  rcases p with ⟨v,w⟩
  rcases b with ⟨x,y⟩
  obtain ⟨hv,hw,ordered⟩ := ordered_mem.mp used
  have scope : (Split.candidates singleParity).all (fun n => Decidable.decide (n < 3)) = true := by decide +kernel
  have xbound : v < 3 := of_decide_eq_true (List.all_eq_true.mp scope v hv)
  have ybound : w < 3 := of_decide_eq_true (List.all_eq_true.mp scope w hw)
  let a (n : Nat) := if n = v then x else if n = w then y else x ^^ y
  have eqn : ∀ e ∈ singleParity.1, e = AffineCertificate.equation (0,1,2,false) :=
    fun _ h => List.mem_singleton.mp h
  refine ⟨a,⟨fun e he => ?_,rfl⟩,?_,?_⟩
  · rw [eqn e he]
    change v < w at ordered
    have choice : (v = 0 ∧ w = 1) ∨ (v = 0 ∧ w = 2) ∨ (v = 1 ∧ w = 2) := by omega
    rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases x <;> cases y <;> rfl
  · simp [a]
  · have ne : w ≠ v := Nat.ne_of_gt ordered
    simp [a,ne]

theorem ternary_hidden_from_pairs (rank cap held width : Nat) :
    learn rank cap held width singleParity = [] ∧
      ¬ ∃ a, Feedback.Units.Model singleParity a ∧ a 0 = true ∧ a 1 = true ∧ a 2 = true := by
  refine ⟨learn_empty_of_four_sided rank cap held width _ parity_all_pairs,?_⟩
  rintro ⟨a,m,h₀,h₁,h₂⟩
  have bad := m.1 (AffineCertificate.equation (0,1,2,false)) List.mem_cons_self
  change a 0 + (a 1 + (a 2 + 0)) = false at bad
  rw [h₀,h₁,h₂] at bad
  cases bad

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Control
