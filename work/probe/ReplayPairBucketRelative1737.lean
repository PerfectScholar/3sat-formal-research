import ResidualScopeGuardStarTriangleFreePacketRelative
import ReplayPairBucketSweep1736

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative.Replay

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (coordinates)
open Signatures (trace)
open Sweep.Replay (coreCase)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

set_option maxHeartbeats 4400000
set_option maxRecDepth 29000

private def residual (f : CNF Nat) : System :=
  let q := Packet.board f
  let forms := coordinates q.width (trace q.width q.rows)
  Peel.trim q.width (Contract.reduce q.width forms (GuardImplicationTable.build (Contract.core forms)))

def threeRelation : System := [⟨[1,1,1,1],0⟩,⟨[1,0,0,0],2⟩]
def outside : CNF Nat := [[(1,false),(2,false)]]

theorem contextual_relation : plan outside threeRelation 0 [1,2,3] =
    some [[(2,false),(3,false)],[(1,false),(3,false)]] := by decide +kernel

theorem context_needed : plan [] threeRelation 0 [1,2,3] = none := by decide +kernel

theorem former_core_projected :
    Sweep.choose 7 (residual coreCase) = none ∧ choose 7 (residual coreCase) = some 2 ∧
      Bucket.boundary 7 2 (Peel.owners (residual coreCase) 2) = [3,5,6] ∧
      project 7 (residual coreCase) 2 = some [] := by decide +kernel

theorem former_core_solved :
    Packet.Sweep.vote coreCase = none ∧ Packet.Relative.vote coreCase = some true := by decide +kernel

theorem raw_core_solved (g : Gadget) (k cap : Nat) :
    Packet.Relative.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack coreCase))) = some true := by
  have well : PositiveOneInExactThreeSAT.syntaxCheck coreCase = true := by decide +kernel
  obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp well
  have rowsPositive : ∀ r ∈ coreCase,Packet.positiveRow r = true :=
    List.all_eq_true.mp (show coreCase.all Packet.positiveRow = true from positive)
  simp [Packet.Relative.decide,Packet.Relative.tryRelative_on_padded_pack g shape rowsPositive,former_core_solved.2]

private def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def majority (a b c : Nat → Bool) (i : Nat) : Bool := maj (a i) (b i) (c i)

private theorem majority_literal (l : Literal Nat) (a b c : Nat → Bool) :
    l.eval (majority a b c) = maj (l.eval a) (l.eval b) (l.eval c) := by
  rcases l with ⟨i,s⟩
  cases s <;> cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
    simp [Literal.eval,majority,maj,ha,hb,hc]

private theorem majority_binary : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Bool,
    (a₁ || a₂) = true → (b₁ || b₂) = true → (c₁ || c₂) = true →
    (maj a₁ b₁ c₁ || maj a₂ b₂ c₂) = true := by decide +kernel

private theorem majority_false : maj false false false = false := rfl

theorem majority_twoCNF {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) {a b c : Nat → Bool}
    (ha : f.eval a = true) (hb : f.eval b = true) (hc : f.eval c = true) :
    f.eval (majority a b c) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have cap := thin r hr
  have aa := (CNF.eval_eq_true_iff ..).mp ha r hr
  have bb := (CNF.eval_eq_true_iff ..).mp hb r hr
  have cc := (CNF.eval_eq_true_iff ..).mp hc r hr
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨x,xs⟩⟩⟩
  · simp [Clause.eval_nil] at aa
  · simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,majority_literal] at *
    simpa only [Bool.or_false,majority_false] using
      majority_binary (l.eval a) false (l.eval b) false (l.eval c) false
        (by simpa using aa) (by simpa using bb) (by simpa using cc)
  · simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,majority_literal] at *
    exact majority_binary _ _ _ _ _ _ aa bb cc
  · simp at cap

private def relation (a : Nat → Bool) : Bool :=
  Bucket.admits threeRelation 0 [(1,a 1),(2,a 2),(3,a 3)]

theorem no_unconditional_twoCNF :
    ¬ ∃ f : CNF Nat,(∀ c ∈ f,c.length ≤ 2) ∧
      (∀ a,(∃ b,f.eval b = true ∧ ∀ i ∈ [1,2,3],b i = a i) ↔ relation a = true) := by
  rintro ⟨f,thin,exactly⟩
  let a (i : Nat) := (i == 1) || (i == 2) || (i == 3)
  let b (i : Nat) := i == 1
  let c (i : Nat) := i == 2
  obtain ⟨a',aa,agreeA⟩ := (exactly a).mpr (by decide +kernel)
  obtain ⟨b',bb,agreeB⟩ := (exactly b).mpr (by decide +kernel)
  obtain ⟨c',cc,agreeC⟩ := (exactly c).mpr (by decide +kernel)
  have yes := (exactly (majority a b c)).mp ⟨majority a' b' c',majority_twoCNF thin aa bb cc,
    fun i hi => by simp [majority,agreeA i hi,agreeB i hi,agreeC i hi]⟩
  have no : relation (majority a b c) = false := by decide +kernel
  rw [no] at yes
  contradiction

#eval (project 7 (residual coreCase) 2,Packet.Relative.vote coreCase,
  plan [] threeRelation 0 [1,2,3],plan outside threeRelation 0 [1,2,3])

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative.Replay
