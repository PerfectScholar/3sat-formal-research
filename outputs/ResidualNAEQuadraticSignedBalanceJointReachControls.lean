import ResidualNAEQuadraticSignedBalanceJointReachNative
import ResidualNAEQuadraticSignedBalancePrimitiveModFourNative
import ResidualNAEQuadraticSignedBalanceModFourInference

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.JointReach.Controls

open Cslib.Logic.PL
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def fromWeights (ws : List Nat) : Vertices := ws.zipIdx.flatMap (fun p=>List.replicate p.1 (p.2,true))
def first : Vertices := fromWeights [2,2,1,1,1,1]
def second : Vertices := fromWeights [3,3,4,2,1,1]
def state : Feedback.State := ([],[first,second])

theorem individually_live : Reach.decideRow first=true ∧ Reach.decideRow second=true := by decide +kernel

theorem joint_rejects : decideJoint first second=false := by decide +kernel

theorem joint_impossible : ¬∃ a : Nat→Bool,|tally a first|≤1 ∧ |tally a second|≤1 := by
  intro h
  have live := (decide_joint_exact first second).mpr h
  rw [joint_rejects] at live
  contradiction

def pairs6 : List Pin := ModFourInference.compactPool [0,1,2,3,4,5]
def assignment (m : Nat) (v : Nat) : Bool := m.testBit v

def firstWitnesses : List Nat := [3,13,14,21,22,25,26,37,38,41,42,49,50,60]
def secondWitnesses : List Nat := [5,6,19,28,35,44,57,58]

def localWitness (r : Vertices) (ms : List Nat) (p : Pin) : Bool :=
  ms.any fun m=>decide (|tally (assignment m) r|≤1) && (edgeBit (assignment m) p.1==p.2)

theorem individual_pairs_live :
    (pairs6.all fun p=>localWitness first firstWitnesses p && localWitness second secondWitnesses p)=true := by
  decide +kernel

theorem local_pair_witness (p : Pin) (pm : p∈pairs6) :
    (∃ a : Nat→Bool,|tally a first|≤1 ∧ edgeBit a p.1=p.2) ∧
    (∃ a : Nat→Bool,|tally a second|≤1 ∧ edgeBit a p.1=p.2) := by
  have h := (List.all_eq_true.mp individual_pairs_live) p pm
  have exactOne (r : Vertices) (ms : List Nat) (h : localWitness r ms p=true) :
      ∃ a : Nat→Bool,|tally a r|≤1 ∧ edgeBit a p.1=p.2 := by
    obtain ⟨m,_,hm⟩ := List.any_eq_true.mp h
    exact ⟨assignment m,of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).2⟩
  exact ⟨exactOne first firstWitnesses (Bool.and_eq_true_iff.mp h).1,
    exactOne second secondWitnesses (Bool.and_eq_true_iff.mp h).2⟩

theorem primitive_pair_queries_live :
    PrimitiveModFour.consistent state=true ∧
      (pairs6.all fun p=>PrimitiveModFour.consistent (ModFourInference.opposed state p))=true := by decide +kernel

def oddA : Vertices := [(0,true),(0,true),(1,true)]
def oddB : Vertices := [(0,true),(1,false),(1,false)]

theorem odd_control : decideJoint oddA oddB=false := by decide +kernel

#print axioms individually_live
#print axioms joint_rejects
#print axioms joint_impossible
#print axioms local_pair_witness
#print axioms primitive_pair_queries_live
#print axioms odd_control

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.JointReach.Controls
