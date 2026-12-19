import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturation

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 12500000
set_option maxRecDepth 53000

private def word (x y z : Nat) (a b c : Bool) : Pins := [(x,a),(y,b),(z,c)]

private def triple (x y z : Nat) : Phases :=
  [word x y z false false false,word x y z false false true,word x y z false true false,
    word x y z false true true,word x y z true false false,word x y z true false true,
    word x y z true true false,word x y z true true true]

def one : Report :=
  ([0,1,2],triple 0 1 2,[word 0 1 2 false false true,word 0 1 2 false true false,word 0 1 2 true false false])

def pair : Report :=
  ([3,4],[[(3,false),(4,false)],[(3,false),(4,true)],[(3,true),(4,false)],[(3,true),(4,true)]],
    [[(3,false),(4,false)],[(3,true),(4,true)]])

private def gate (released : Bool) : Report :=
  let z := word 3 4 5
  ([3,4,5],triple 3 4 5,(if released then [z false false false] else []) ++
    [z false false true,z false true false,z false true true,z true false false,z true false true,z true true true])

def exterior : CNF Nat := [[(0,true),(5,true)],[(1,false),(5,true)],[(2,false),(5,true)]]

def sample (released : Bool) : Batch := (exterior,[pair,gate released,one])

def mergedPair : Report :=
  ([3,3],[[(3,false),(3,false)],[(3,true),(3,true)]],[[(3,false),(3,false)],[(3,true),(3,true)]])

def mergedGate (released : Bool) : Report :=
  let z := word 3 3 5
  ([3,3,5],[z false false false,z false false true,z true true false,z true true true],
    (if released then [z false false false] else []) ++ [z false false true,z true true true])

def merged (released : Bool) : Batch := (exterior,[mergedPair,mergedGate released,one])

def resolved : Batch := ([],[mergedPair,mergedPair,one])

def firstWords : List Names := [[0],[0,3],[0,5],[1,3,4,5],[2,3,4,5]]
def stopWords : List Names := [[0],[0,3,5],[1,5],[2,5],[1,3,5],[2,3,5]]
def finalWords : List Names := [[0],[1],[2],[0,3],[1,3],[2,3]]

private theorem report_ready {r : Report} (feasible : r.2.1 = ProjectedPins.projection exterior r.1)
    (accept : r.2.2.all r.2.1.contains = true) :
    (∀ pins, pins ∈ r.2.1 ↔ pins ∈ ProjectedPins.projection exterior r.1) ∧ r.2.2 ⊆ r.2.1 :=
  ⟨fun p => by rw [feasible],fun p h => List.contains_iff_mem.mp (List.all_eq_true.mp accept p h)⟩

theorem root_ready (released : Bool) : Ready (sample released) := by
  have thin : exterior.all (fun r => Decidable.decide (r.length ≤ 2)) = true := by decide +kernel
  refine ⟨fun r h => of_decide_eq_true (List.all_eq_true.mp thin r h),?_⟩
  intro r hr
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact report_ready (beq_iff_eq.mp (by decide +kernel)) (by decide +kernel)
  · cases released <;> exact report_ready (beq_iff_eq.mp (by decide +kernel)) (by decide +kernel)
  · exact report_ready (beq_iff_eq.mp (by decide +kernel)) (by decide +kernel)

theorem first_found (released : Bool) : Alias.find (sample released) = some (4,3,false) := by
  cases released <;> apply beq_iff_eq.mp <;> decide +kernel

def checks (b : Batch) (a : Names) : Bool :=
  b.1.eval a.contains && b.2.all fun r => r.2.2.contains (stamp r.1 a.contains)

theorem model_of_check {b : Batch} {a : Names} (h : checks b a = true) : Model b a.contains := by
  simpa only [checks,Model,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] using h

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

