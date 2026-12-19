import ResidualNAEQuadraticCliqueSymmetricPairJointPatterns
import ResidualNAEQuadraticCliqueSymmetricPairJointTransformNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

open TernaryProfile (Spin)
open Cslib Turing.MultiTapeTM

set_option maxHeartbeats 1150000

abbrev Bank := List (List Spin) × List (List Spin)

def bankStart : Bank := ([[]],[[]])

def expandBank (b : Bank) : Bank :=
  (b.1.map (0::·) ++ b.1.map (1::·) ++ b.1.map (2::·),
   b.2.map (0::·) ++ b.1.map (1::·))

def bankStep (cap : Nat) (b : Bank) : Bank :=
  if 3*b.1.length ≤ cap then expandBank b else b

def bankRun (cap count : Nat) : Bank :=
  (bankStep cap)^[count] bankStart

/-- Reject the size before constructing even the first level of the bank. -/
def codes (cap count : Nat) : Option (List (List Spin)) :=
  if 3^count ≤ cap then some (bankRun cap count).2 else none

theorem bankRun_exact {cap count : Nat} (fits : 3^count ≤ cap) :
    bankRun cap count = (patterns count,representatives count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have grow : 3^count ≤ 3^(count+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    unfold bankRun
    rw [Function.iterate_succ_apply']
    change bankStep cap (bankRun cap count) = _
    rw [ih (grow.trans fits)]
    have next : 3*(patterns count).length ≤ cap := by
      rw [patterns_size,Nat.mul_comm 3,← pow_succ]
      exact fits
    simp only [bankStep,next,ite_true]
    rfl

theorem codes_exact (cap count : Nat) :
    codes cap count = if 3^count ≤ cap then some (representatives count) else none := by
  by_cases h : 3^count ≤ cap
  · simp [codes,h,bankRun_exact h]
  · simp [codes,h]

theorem codes_some {cap count : Nat} {ws : List (List Spin)} (h : codes cap count = some ws) :
    3^count ≤ cap ∧ ws = representatives count := by
  rw [codes_exact] at h
  split at h
  next enough => exact ⟨enough,(Option.some.inj h).symm⟩
  next => cases h

private structure BankBounds (cap round : Nat) (b : Bank) : Prop where
  full : b.1.length ≤ max 1 cap
  reps : b.2.length ≤ b.1.length
  width₁ : ∀ w ∈ b.1, w.length ≤ round
  width₂ : ∀ w ∈ b.2, w.length ≤ round

private theorem bank_step_bounds {cap i : Nat} {b : Bank} (old : BankBounds cap i b) :
    BankBounds cap (i+1) (bankStep cap b) := by
  by_cases h : 3*b.1.length ≤ cap
  · simp only [bankStep,h,ite_true]
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [expandBank,List.length_append,List.length_map,show ∀ n : Nat, n+n+n = 3*n by omega]
        using h.trans (Nat.le_max_right 1 cap)
    · simp only [expandBank,List.length_append,List.length_map]
      have cmp := old.reps
      omega
    · intro w hw
      simp only [expandBank,List.mem_append,List.mem_map] at hw
      rcases hw with ((⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩) <;>
        exact Nat.add_le_add_right (old.width₁ _ hv) 1
    · intro w hw
      simp only [expandBank,List.mem_append,List.mem_map] at hw
      rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
      · exact Nat.add_le_add_right (old.width₂ _ hv) 1
      · exact Nat.add_le_add_right (old.width₁ _ hv) 1
  · simp only [bankStep,h,ite_false]
    exact ⟨old.full,old.reps,fun _ h => (old.width₁ _ h).trans (Nat.le_succ i),
      fun _ h => (old.width₂ _ h).trans (Nat.le_succ i)⟩

private theorem bank_bounds (cap i : Nat) : BankBounds cap i ((bankStep cap)^[i] bankStart) := by
  induction i with
  | zero => exact ⟨Nat.le_max_left ..,le_rfl,by simp [bankStart],by simp [bankStart]⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact bank_step_bounds ih

abbrev encWord := encList encSpin
abbrev encWords := encList encWord
abbrev encBank := encPair encWords encWords

def bankCap (n : Nat) : Nat := 3*(n*(2*(n*9)+1))+1

private theorem spin_width (s : Spin) : (encSpin s).length ≤ 4 := by
  fin_cases s <;> decide

theorem bank_storage (cap i n : Nat) (hc : cap ≤ n) (hn : 1 ≤ n) (hi : i ≤ n) :
    (encBank ((bankStep cap)^[i] bankStart)).length ≤ bankCap n := by
  let b := (bankStep cap)^[i] bankStart
  have shape := bank_bounds cap i
  have w₁ : b.1.length ≤ n := shape.full.trans (max_le hn hc)
  have w₂ : b.2.length ≤ n := shape.reps.trans w₁
  have row (w : List Spin) (h : w.length ≤ i) : (encWord w).length ≤ n*9 :=
    (length_encList_le encSpin w (fun s _ => spin_width s)).trans
      (Nat.mul_le_mul_right _ (h.trans hi))
  have full : (encWords b.1).length ≤ n*(2*(n*9)+1) :=
    (length_encList_le encWord b.1 (fun w h => row w (shape.width₁ w h))).trans
    (Nat.mul_le_mul_right _ w₁)
  have reps : (encWords b.2).length ≤ n*(2*(n*9)+1) :=
    (length_encList_le encWord b.2 (fun w h => row w (shape.width₂ w h))).trans
    (Nat.mul_le_mul_right _ w₂)
  change (encBank b).length ≤ bankCap n
  rw [encBank,length_encPair,bankCap]
  omega

#print axioms bankRun_exact
#print axioms codes_exact
#print axioms bank_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
