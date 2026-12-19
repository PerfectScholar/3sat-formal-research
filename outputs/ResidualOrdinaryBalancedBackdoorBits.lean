import ResidualOrdinaryBalancedBackdoorEngine

namespace CanonicalResidual.OrdinaryBalancedBackdoor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Token value ask op sectionCode cutCode boards N B K L R C G M O Tok Code)

set_option maxRecDepth 22500
set_option maxHeartbeats 9000000

theorem code_board {side : Section} {b : Packet} (used : ask b ∈ sectionCode side) :
    b ∈ boards side := by
  cases side with
  | none => simp [sectionCode,value,ask] at used
  | some bs =>
    simp only [sectionCode,List.mem_cons,ask,value,Sum.inl_ne_inr,false_or] at used
    obtain ⟨q,listed,part⟩ := List.mem_flatMap.mp used
    have eq : b = q := by simpa [ask,op] using part
    subst q
    exact listed

private theorem offered_size {s b : Packet} (used : ask b ∈ offer s) :
    b.1 = [] ∧ (C b.2).length ≤ (C s.2).length := by
  cases h : leaf s with
  | some t => simp [offer,h,ask,value] at used
  | none =>
    cases pick : choose s with
    | none => simp [offer,h,pick,ask,value] at used
    | some v =>
      simp only [offer,h,pick,cutCode,List.mem_append,List.mem_singleton,ask,op,Sum.inl_ne_inr,or_false]
        at used
      have side (bit : Bool) (found : ask b ∈ sectionCode (restrictSection s v bit)) :
          b.1 = [] ∧ (C b.2).length ≤ (C s.2).length := by
        have hb := piece_size (code_board found)
        exact ⟨hb.1,hb.2.trans (restrict_size s.2 v bit)⟩
      exact used.elim (side false) (side true)

theorem waves_sizes (n : Nat) (f : Formula) :
    ∀ b, ask b ∈ expand^[n] (sectionCode (separate f)) →
      b.1 = [] ∧ (C b.2).length ≤ (C f).length := by
  induction n with
  | zero => exact fun _ h => piece_size (code_board h)
  | succ n ih =>
    intro b used
    rw [Function.iterate_succ_apply'] at used
    obtain ⟨t,listed,child⟩ := List.mem_flatMap.mp used
    cases t with
    | inr t => simp [step,ask] at child
    | inl s =>
      have facts := offered_size child
      exact ⟨facts.1,facts.2.trans (ih s listed).2⟩

def codeBudget (f : Formula) : Nat := rootBudget f * (2*((C f).length+4)+1)

theorem waves_bits (n : Nat) (f : Formula) :
    (Code (expand^[n] (sectionCode (separate f)))).length ≤ codeBudget f := by
  let xs := expand^[n] (sectionCode (separate f))
  have count : xs.length ≤ rootBudget f := (length_le_mass _).trans ((iterate_mass ..).trans (root_mass f))
  have bound (t : Token) (used : t ∈ xs) : (Tok t).length ≤ (C f).length+4 := by
    rcases t with b | (verdict | label)
    · obtain ⟨empty,cap⟩ := waves_sizes n f b used
      change (M b).length+1 ≤ _
      rw [length_encPair,empty]
      have h : (G []).length = 0 := rfl
      rw [h]
      omega
    · rcases verdict with _ | v
      · change 2 ≤ (C f).length+4
        omega
      · change 4 ≤ (C f).length+4
        omega
    · change 3 ≤ (C f).length+4
      omega
  exact (length_encList_le Tok xs bound).trans (Nat.mul_le_mul_right _ count)

#print axioms waves_sizes
#print axioms waves_bits

end CanonicalResidual.OrdinaryBalancedBackdoor
