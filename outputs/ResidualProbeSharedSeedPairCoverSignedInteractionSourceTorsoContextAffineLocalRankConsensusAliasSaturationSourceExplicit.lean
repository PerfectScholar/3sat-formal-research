import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSourceAlias
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTablesFullProjection

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 600000
attribute [local irreducible] observe observeSite collect gather layout ProjectedPins.viable

def pairSite : Names := [3,4]
def choiceSite : Names := [0,1,2]

def attached (c : Nat → Bool) (z x y : Bool) : Nat → Bool
  | 3 => x
  | 4 => y
  | 5 => z
  | 6 => x
  | 7 => y
  | v => c v

private def canonical : Nat → Bool := ([0] : Names).contains

private theorem attached_model (c : Nat → Bool) (z x y : Bool)
    (ok : z = true ∨ (c 0 = true ∧ c 1 = false ∧ c 2 = false)) :
    exterior.eval (attached c z x y) = true := by
  change (star ++ (equation (6,3,false) ++ equation (7,4,false))).eval (attached c z x y) = true
  rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true,equation_exact,equation_exact]
  refine ⟨?_,rfl,rfl⟩
  rcases ok with yes | ⟨a,b,c'⟩
  · simp [star,attached,yes,CNF.eval_cons,Clause.eval_cons,Literal.eval,CNF.eval_nil,Clause.eval_nil]
  · simp [star,attached,a,b,c',CNF.eval_cons,Clause.eval_cons,Literal.eval,CNF.eval_nil,Clause.eval_nil]

private theorem exterior_thin : ProjectedPins.Binary exterior := by
  have checked : exterior.all (fun row => Decidable.decide (row.length ≤ 2)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem mem_pair {v : Nat} (use : v ∈ pairSite) : v = 3 ∨ v = 4 := by
  simpa [pairSite] using use

private theorem mem_gate {v : Nat} (use : v ∈ gatePorts) : v = 6 ∨ v = 7 ∨ v = 5 := by
  simpa [gatePorts] using use

private theorem mem_choice {v : Nat} (use : v ∈ choiceSite) : v = 0 ∨ v = 1 ∨ v = 2 := by
  simpa [choiceSite] using use

private theorem pair_full : ProjectedPins.projection exterior pairSite = allStamps pairSite := by
  apply full_projection exterior_thin (by decide)
  intro a
  refine ⟨attached canonical true (a 3) (a 4),attached_model _ _ _ _ (Or.inl rfl),?_⟩
  intro v used
  rcases mem_pair used with rfl | rfl <;> rfl

private theorem gate_full : ProjectedPins.projection exterior gatePorts = allStamps gatePorts := by
  apply full_projection exterior_thin (by decide)
  intro a
  refine ⟨attached canonical (a 5) (a 6) (a 7),attached_model _ _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩),?_⟩
  intro v used
  rcases mem_gate used with rfl | rfl | rfl <;> rfl

private theorem choice_full : ProjectedPins.projection exterior choiceSite = allStamps choiceSite := by
  apply full_projection exterior_thin (by decide)
  intro a
  refine ⟨attached a true false false,attached_model _ _ _ _ (Or.inl rfl),?_⟩
  intro v used
  rcases mem_choice used with rfl | rfl | rfl <;> rfl

def scopedBit (pins : Pins) (v : Nat) : Bool := pins.contains (v,true)

private theorem scoped_stamp (a : Nat → Bool) {ns : Names} {v : Nat} (used : v ∈ ns) :
    scopedBit (stamp ns a) v = a v := by
  apply Bool.eq_iff_iff.mpr
  rw [scopedBit,List.contains_iff_mem]
  refine ⟨?_,?_⟩
  · intro present
    obtain ⟨w,_,shape⟩ := List.mem_map.mp present
    have same : w = v := congrArg Prod.fst shape
    exact same ▸ congrArg Prod.snd shape
  · intro value
    exact List.mem_map.mpr ⟨v,used,Prod.ext rfl value⟩

def pairAccepts (row : Pins) : Bool := scopedBit row 3 == scopedBit row 4

def gateAccepts (released : Bool) (row : Pins) : Bool :=
  scopedBit row 5 || ((scopedBit row 6 ^^ scopedBit row 7) == !released)

def choiceAccepts (row : Pins) : Bool := row.countP Prod.snd == 1

def packet (ports : Names) (accepts : Pins → Bool) : Report :=
  (ports,allStamps ports,(allStamps ports).filter accepts)

def concrete (released : Bool) : Batch :=
  (exterior,[packet pairSite pairAccepts,packet gatePorts (gateAccepts released),packet choiceSite choiceAccepts])

private theorem pair_piece (released : Bool) :
    piece (source released) pairSite = ([⟨[3,4],false⟩],[]) := by
  cases released <;> decide +kernel

private theorem choice_piece (released : Bool) :
    piece (source released) choiceSite = ([⟨[0,1,2],true⟩],choice) := by
  cases released <;> decide +kernel

private theorem pair_semantics (released : Bool) (a : Nat → Bool) :
    Extends (piece (source released) pairSite) pairSite a ↔ a 3 = a 4 := by
  rw [pair_piece]
  have parity (b : Nat → Bool) :
      (⟨[3,4],false⟩ : AffineEquation Nat).Holds b ↔ b 3 = b 4 := by
    cases h₃ : b 3 <;> cases h₄ : b 4 <;>
      simp [AffineEquation.Holds,h₃,h₄,Bool.add_eq_xor]
  constructor
  · rintro ⟨w,affine,_,agree⟩
    exact (agree 3 (by decide)).symm.trans
      (((parity w).mp (affine _ List.mem_cons_self)).trans (agree 4 (by decide)))
  · intro eq
    refine ⟨a,?_,rfl,fun _ _ => rfl⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact (parity a).mpr eq

private theorem choice_semantics (released : Bool) (a : Nat → Bool) :
    Extends (piece (source released) choiceSite) choiceSite a ↔ choiceAccepts (stamp choiceSite a) = true := by
  rw [choice_piece]
  have compatible (b : Nat → Bool) :
      (⟨[0,1,2],true⟩ : AffineEquation Nat).Holds b ∧ choice.eval b = true ↔
        choiceAccepts (stamp choiceSite b) = true := by
    cases h₀ : b 0 <;> cases h₁ : b 1 <;> cases h₂ : b 2 <;>
      simp [AffineEquation.Holds,Bool.add_eq_xor,choice,CNF.eval_cons,CNF.eval_nil,
        Clause.eval_cons,Clause.eval_nil,Literal.eval,choiceAccepts,stamp,choiceSite,h₀,h₁,h₂]
  constructor
  · rintro ⟨w,affine,body,agree⟩
    have stamps : stamp choiceSite w = stamp choiceSite a := by
      unfold stamp
      exact List.map_congr_left (fun v hv => Prod.ext rfl (agree v hv))
    rw [←stamps]
    exact (compatible w).mp ⟨affine _ List.mem_cons_self,body⟩
  · intro accepted
    obtain ⟨affine,body⟩ := (compatible a).mpr accepted
    refine ⟨a,?_,body,fun _ _ => rfl⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact affine

private theorem short_source (released : Bool) : ProjectedPins.Binary (source released).2 := by
  have all : (source released).2.all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases released <;> decide +kernel
  exact fun _ hr => of_decide_eq_true (List.all_eq_true.mp all _ hr)

private theorem exact_pair (released : Bool) :
    observe 2 8 exterior (piece (source released) pairSite) pairSite = some (packet pairSite pairAccepts) := by
  have localThin := piece_width (short_source released) pairSite
  have fits : (piece (source released) pairSite).1.length ≤ 2 := by
    rw [pair_piece]; decide
  obtain ⟨r,found⟩ := observe_complete (w := 2) exterior_thin localThin fits
    (by decide : pairSite.length ≤ 2) (by decide : 2^2 ≤ 8)
  have exactRow := observe_rows_of_extension exterior_thin localThin found pair_full
    (keep := pairAccepts) (fun a _ => by
      simp only [pairAccepts,scoped_stamp a (by decide : 3 ∈ pairSite),
        scoped_stamp a (by decide : 4 ∈ pairSite),beq_iff_eq]
      exact (pair_semantics released a).symm)
  rw [found,exactRow]
  rfl

private theorem exact_gate (released : Bool) :
    observe 2 8 exterior (piece (source released) gateSite) gatePorts =
      some (packet gatePorts (gateAccepts released)) := by
  have localThin := piece_width (short_source released) gateSite
  have fits : (piece (source released) gateSite).1.length ≤ 2 := by
    cases released <;> decide +kernel
  obtain ⟨r,found⟩ := observe_complete (w := 3) exterior_thin localThin fits
    (by decide : gatePorts.length ≤ 3) (by decide : 2^3 ≤ 8)
  have exactRow := observe_rows_of_extension exterior_thin localThin found gate_full
    (keep := gateAccepts released) (fun a _ => by
      simp only [gateAccepts,scoped_stamp a (by decide : 5 ∈ gatePorts),
        scoped_stamp a (by decide : 6 ∈ gatePorts),scoped_stamp a (by decide : 7 ∈ gatePorts)]
      exact (gate_extension released a).symm)
  rw [found,exactRow]
  rfl

private theorem exact_choice (released : Bool) :
    observe 2 8 exterior (piece (source released) choiceSite) choiceSite =
      some (packet choiceSite choiceAccepts) := by
  have localThin := piece_width (short_source released) choiceSite
  have fits : (piece (source released) choiceSite).1.length ≤ 2 := by
    rw [choice_piece]; decide
  obtain ⟨r,found⟩ := observe_complete (w := 3) exterior_thin localThin fits
    (by decide : choiceSite.length ≤ 3) (by decide : 2^3 ≤ 8)
  have exactRow := observe_rows_of_extension exterior_thin localThin found choice_full
    (keep := choiceAccepts) (fun a _ => (choice_semantics released a).symm)
  rw [found,exactRow]
  rfl

theorem concrete_collected (released : Bool) : collect 2 8 (source released) = some (concrete released) := by
  have narrow : (source released).2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr (fun r used => decide_eq_true (short_source released r used))
  let a := canonical
  have checked : (source released).1.all (fun e => Decidable.decide (e.Holds a)) = true := by
    cases released <;> decide +kernel
  have live : XORSAT.solve (source released).1 = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨a,fun e used => of_decide_eq_true (List.all_eq_true.mp checked e used)⟩
  rw [collect,ite_eq_left narrow,ite_eq_left live]
  change finish (layout (source released)).2 (gather 2 8 (source released) (layout (source released))) = _
  rw [source_layout,gather]
  change finish exterior ([pairSite,gateSite,choiceSite].map
    (observeSite 2 8 (source released) exterior exterior.distinctVars)) = _
  have p : boundary exterior.distinctVars pairSite = pairSite := by decide +kernel
  have g : boundary exterior.distinctVars gateSite = gatePorts := by decide +kernel
  have c : boundary exterior.distinctVars choiceSite = choiceSite := by decide +kernel
  simp only [List.map_cons,List.map_nil,observeSite,p,g,c,exact_pair,exact_gate,exact_choice,finish]
  rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl
