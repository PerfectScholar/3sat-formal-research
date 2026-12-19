import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSourceFixture
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 300000
attribute [local irreducible] ProjectedPins.viable observe observeSite gather finish collect

def gateSite : Names := [6,7,8,5,9]
def gatePorts : Names := [6,7,5]

theorem source_layout (released : Bool) :
    layout (source released) = ([[3,4],gateSite,[0,1,2]],exterior) := by
  cases released <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem source_thin (released : Bool) : ProjectedPins.Binary (source released).2 := by
  have checked : (source released).2.all (fun row => Decidable.decide (row.length ≤ 2)) = true := by
    cases released <;> decide +kernel
  exact fun _ h => of_decide_eq_true (List.all_eq_true.mp checked _ h)

private theorem site_sizes (released : Bool) :
    ∀ b ∈ (layout (source released)).1,
      (piece (source released) b).1.length ≤ 2 ∧
        (boundary (layout (source released)).2.distinctVars b).length ≤ 3 := by
  have checked : (layout (source released)).1.all (fun b =>
      Decidable.decide ((piece (source released) b).1.length ≤ 2 ∧
        (boundary (layout (source released)).2.distinctVars b).length ≤ 3)) = true := by
    cases released <;> decide +kernel
  exact fun _ h => of_decide_eq_true (List.all_eq_true.mp checked _ h)

theorem source_collects (released : Bool) : ∃ batch, collect 2 8 (source released) = some batch :=
  collect_complete (w := 3) (source_thin released) (by decide)
    (fun b hb => (site_sizes released b hb).1) (fun b hb => (site_sizes released b hb).2)

private theorem affine_live (released : Bool) : XORSAT.solve (source released).1 = true := by
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨([0] : Names).contains,?_⟩
  intro e he
  change e ∈ ([⟨[0,1,2],true⟩,⟨[6,7,8],false⟩,⟨[5,8,9],false⟩,⟨[3,4],false⟩] :
    XORSAT.System) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide +kernel

attribute [local irreducible] layout

private theorem finish_reports {base : CNF Nat} {reports : List (Option Report)} {batch : Batch}
    (h : finish base reports = some batch) :
    reports.all Option.isSome = true ∧ batch = (base,reports.filterMap id) := by
  unfold finish at h
  split at h
  · exact ⟨by assumption,(Option.some.inj h).symm⟩
  · contradiction

theorem collected_gate {released : Bool} {batch : Batch}
    (collected : collect 2 8 (source released) = some batch) :
    batch.1 = exterior ∧ ∃ report ∈ batch.2, report.1 = gatePorts ∧
      observe 2 8 exterior (piece (source released) gateSite) gatePorts = some report := by
  have thin : (source released).2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun _ hr => decide_eq_true (source_thin released _ hr)
  have gathered : finish (layout (source released)).2
      (gather 2 8 (source released) (layout (source released))) = some batch := by
    rw [collect,ite_eq_left thin,ite_eq_left (affine_live released)] at collected
    exact collected
  obtain ⟨completed,batchEq⟩ := finish_reports gathered
  have ext : (layout (source released)).2 = exterior := congrArg Prod.snd (source_layout released)
  have baseEq : batch.1 = (layout (source released)).2 := congrArg Prod.fst batchEq
  refine ⟨baseEq.trans ext,?_⟩
  let observed := observeSite 2 8 (source released) (layout (source released)).2
    (layout (source released)).2.distinctVars gateSite
  have listed : observed ∈ gather 2 8 (source released) (layout (source released)) := by
    unfold gather
    apply List.mem_map_of_mem
    rw [source_layout]
    simp
  obtain ⟨r,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp completed _ listed)
  have gate : observe 2 8 exterior (piece (source released) gateSite) gatePorts = some r := by
    have ports : boundary exterior.distinctVars gateSite = gatePorts := by decide +kernel
    unfold observed at wrote
    rw [observeSite,ext,ports] at wrote
    exact wrote
  have used : r ∈ batch.2 := by
    rw [batchEq]
    exact List.mem_filterMap.mpr ⟨observed,listed,wrote⟩
  exact ⟨r,used,(observe_data gate).1,gate⟩

theorem collected_first {released : Bool} {batch : Batch}
    (collected : collect 2 8 (source released) = some batch) :
    ∃ r tail, batch.2 = r :: tail ∧
      observe 2 8 exterior (piece (source released) [3,4]) [3,4] = some r := by
  have thin : (source released).2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun _ hr => decide_eq_true (source_thin released _ hr)
  have finished : finish (layout (source released)).2
      (gather 2 8 (source released) (layout (source released))) = some batch := by
    rw [collect,ite_eq_left thin,ite_eq_left (affine_live released)] at collected
    exact collected
  let first := observe 2 8 exterior (piece (source released) [3,4]) [3,4]
  let rest := [gateSite,[0,1,2]].map (observeSite 2 8 (source released) exterior exterior.distinctVars)
  have reports : gather 2 8 (source released) (layout (source released)) = first :: rest := by
    rw [source_layout,gather]
    change observeSite 2 8 (source released) exterior exterior.distinctVars [3,4] :: rest =
      first :: rest
    have ports : boundary exterior.distinctVars [3,4] = [3,4] := by decide +kernel
    unfold first
    rw [observeSite,ports]
  obtain ⟨complete,same⟩ := finish_reports finished
  rw [reports] at complete same
  have live := List.all_eq_true.mp complete first List.mem_cons_self
  obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp live
  have order : batch.2 = r :: rest.filterMap id := by
    rw [same,found]
    rfl
  exact ⟨r,rest.filterMap id,order,found⟩

private theorem gate_piece (released : Bool) :
    piece (source released) gateSite =
      ([⟨[6,7,8],false⟩,⟨[5,8,9],false⟩], [[(8,!released),(5,true)]]) := by
  cases released <;> apply beq_iff_eq.mp <;> decide +kernel

private def gateWitness (a : Nat → Bool) : Nat → Bool :=
  fun n => if n = 8 then a 6 ^^ a 7 else if n = 9 then a 5 ^^ (a 6 ^^ a 7) else a n

theorem gate_extension (released : Bool) (a : Nat → Bool) :
    Extends (piece (source released) gateSite) gatePorts a ↔
      (a 5 || ((a 6 ^^ a 7) == !released)) = true := by
  rw [gate_piece]
  constructor
  · rintro ⟨w,parity,guards,agrees⟩
    have p := parity ⟨[6,7,8],false⟩ (by simp)
    have h6 := agrees 6 (by decide : 6 ∈ gatePorts)
    have h7 := agrees 7 (by decide : 7 ∈ gatePorts)
    have h5 := agrees 5 (by decide : 5 ∈ gatePorts)
    have value : w 8 = (a 6 ^^ a 7) := by
      simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h6,h7] at p
      cases h8 : w 8 <;> cases h6' : a 6 <;> cases h7' : a 7 <;>
        simp only [h8,h6',h7'] at p <;>
        first | rfl | exact False.elim ((of_decide_eq_false (by decide +kernel)) p)
    change CNF.eval w ([[(8,!released),(5,true)]] : CNF Nat) = true at guards
    simpa [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
      Literal.eval,value,h5,Bool.or_comm] using guards
  · intro valid
    refine ⟨gateWitness a,?_,?_,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · cases h6 : a 6 <;> cases h7 : a 7 <;>
          simp [AffineEquation.Holds,gateWitness,h6,h7] <;> decide +kernel
      · cases h6 : a 6 <;> cases h7 : a 7 <;> cases h5 : a 5 <;>
          simp [AffineEquation.Holds,gateWitness,h6,h7,h5] <;> decide +kernel
    · change CNF.eval (gateWitness a) ([[(8,!released),(5,true)]] : CNF Nat) = true
      simpa [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
        gateWitness,Bool.or_comm] using valid
    · intro v hv
      have v8 : v ≠ 8 := fun eq => by subst v; exact (by decide : 8 ∉ gatePorts) hv
      have v9 : v ≠ 9 := fun eq => by subst v; exact (by decide : 9 ∉ gatePorts) hv
      simp [gateWitness,v8,v9]

theorem collected_gate_exact {released : Bool} {batch : Batch}
    (collected : collect 2 8 (source released) = some batch) :
    batch.1 = exterior ∧ ∃ report ∈ batch.2, report.1 = gatePorts ∧
      ∀ a, exterior.eval a = true →
        (stamp report.1 a ∈ report.2.2 ↔ (a 5 || ((a 6 ^^ a 7) == !released)) = true) := by
  obtain ⟨base,r,used,ports,observed⟩ := collected_gate collected
  have binary : ProjectedPins.Binary exterior := by
    rw [←base]
    exact (collect_spec collected).1.1
  exact ⟨base,r,used,ports,fun a ha =>
    (observe_exact observed binary (piece_width (source_thin released) _) ha).trans
      (gate_extension released a)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl
