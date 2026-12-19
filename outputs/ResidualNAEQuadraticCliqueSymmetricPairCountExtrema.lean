import ResidualNAEQuadraticCliqueSymmetricPairCountEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts

open Iteration (Feasible)

set_option maxHeartbeats 1350000

/-- Index j represents net difference j - n. Only one support size is needed for each index. -/
def netChoice (n : Nat) (rate : Int) (j : Nat) : Counts :=
  let p := j-n
  let q := n-j
  let add := if rate < 0 then (n-p-q)/2 else 0
  (p+add,q+add)

def netChoices (n : Nat) (rate : Int) : List Counts :=
  (List.range (2*n+1)).map (netChoice n rate)

theorem net_choice_count (n : Nat) (rate : Int) : (netChoices n rate).length = 2*n+1 := by
  simp [netChoices]

theorem net_choice_fit (n : Nat) (rate : Int) {j : Nat} (h : j < 2*n+1) :
    (netChoice n rate j).1+(netChoice n rate j).2 ≤ n := by
  unfold netChoice
  dsimp only
  split <;> omega

private theorem net_index (n : Nat) (c : Counts) (h : c.1+c.2 ≤ n) :
    n+c.1-c.2 < 2*n+1 := by omega

theorem net_choice_dominates (n : Nat) (rate : Int) (c : Counts) (h : c.1+c.2 ≤ n) :
    ∃ c' ∈ netChoices n rate, linear c' = linear c ∧ rate*active c' ≤ rate*active c := by
  let j := n+c.1-c.2
  let c' := netChoice n rate j
  have mem : c' ∈ netChoices n rate :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr (net_index n c h),rfl⟩
  refine ⟨c',mem,?_,?_⟩
  · dsimp only [c',j,netChoice,linear]
    split <;> omega
  · by_cases neg : rate < 0
    · apply mul_le_mul_of_nonpos_left _ (le_of_lt neg)
      have parity : c.1+c.2 = (j-n)+(n-j)+2*min c.1 c.2 := by omega
      simp only [c',netChoice,neg,ite_true,active]
      omega
    · apply mul_le_mul_of_nonneg_left _ (le_of_not_gt neg)
      simp only [c',netChoice,neg,ite_false,active,add_zero]
      omega

def leftRate (m : Model) : Int := m.2.1.1-m.2.2.1
def rightRate (m : Model) : Int := m.2.1.2-m.2.2.2.1

def netReaches (m : Model) (t : Int) : Bool :=
  (netChoices m.1.1.length (leftRate m)).any fun a =>
    (netChoices m.1.2.length (rightRate m)).any fun b => decide (score m a b ≤ t)

private theorem selected_fit {n : Nat} {rate : Int} {c : Counts} (h : c ∈ netChoices n rate) :
    c ∈ choices n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact (seen_choice ..).mpr (net_choice_fit n rate (List.mem_range.mp hj))

theorem net_reaches_exact (m : Model) (t : Int) : netReaches m t = reaches m t := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨a,ha,next⟩ := List.any_eq_true.mp h
    obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp next
    exact List.any_eq_true.mpr ⟨a,selected_fit ha,List.any_eq_true.mpr ⟨b,selected_fit hb,yes⟩⟩
  · intro h
    obtain ⟨a,ha,next⟩ := List.any_eq_true.mp h
    obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp next
    obtain ⟨a',seenA,linA,leA⟩ := net_choice_dominates m.1.1.length (leftRate m) a ((seen_choice ..).mp ha)
    obtain ⟨b',seenB,linB,leB⟩ := net_choice_dominates m.1.2.length (rightRate m) b ((seen_choice ..).mp hb)
    have lower : score m a' b' ≤ score m a b := by
      unfold score
      rw [linA,linB]
      unfold leftRate at leA
      unfold rightRate at leB
      linarith only [leA,leB]
    exact List.any_eq_true.mpr ⟨a',seenA,List.any_eq_true.mpr
      ⟨b',seenB,decide_eq_true (lower.trans (of_decide_eq_true yes))⟩⟩

def netCheck (es : List Coupling) (ps : List Key) : Bool :=
  let m := discover es ps
  fits es ps m && !netReaches m (-1)

theorem net_check_eq (es : List Coupling) (ps : List Key) : netCheck es ps = classCheck es ps := by
  simp only [netCheck,classCheck,net_reaches_exact]

def combinedNet (es : List Coupling) (ps : List Key) : Bool :=
  netCheck es ps || TernaryProfile.combinedCheck es ps

def recognizeWithNetCounts := recognizeWith combinedNet

theorem recognize_net_eq : recognizeWithNetCounts = recognizeWithCounts := by
  apply congrArg recognizeWith
  funext es ps
  simp only [combinedNet,combined,net_check_eq]

theorem recognize_with_net_counts_exact {e q : Energy} (h : recognizeWithNetCounts e = some q) :
    Feasible q ↔ Feasible e := recognize_with_counts_exact (by rwa [recognize_net_eq] at h)

#print axioms net_choice_count
#print axioms net_choice_dominates
#print axioms net_reaches_exact
#print axioms recognize_with_net_counts_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts
