import ResidualOrdinaryBalancedPairBackdoorEngine

namespace CanonicalResidual.OrdinaryBalancedPairBackdoor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open OrdinaryBalancedBackdoor (Packet separate restrictSection code_board piece_size restrict_size)
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Token value ask op sectionCode cutCode boards N B K L R C G M O Tok Code)

set_option maxRecDepth 22500
set_option maxHeartbeats 9000000

private theorem pair_code_board {p : PairPlan} {b : Packet} (used : ask b ∈ pairCode p) :
    b ∈ pairBoards p := by
  cases p with
  | inr side => exact code_board used
  | inl data =>
    obtain ⟨a,c,d⟩ := data
    have no (bit : Bool) : ask b ∉ [op bit] := by simp [ask,op]
    simp only [pairCode,cutCode,List.mem_append,no,or_false] at used
    rcases used with ha | hc | hd
    · exact List.mem_append_left _ (List.mem_append_left _ (code_board ha))
    · exact List.mem_append_left _ (List.mem_append_right _ (code_board hc))
    · exact List.mem_append_right _ (code_board hd)

theorem plan_code_board {p : Plan} {b : Packet} (used : ask b ∈ planCode p) :
    b ∈ planBoards p := by
  cases p with
  | inl pair => exact pair_code_board used
  | inr data =>
    obtain ⟨a,c⟩ := data
    have no : ask b ∉ [op true] := by simp [ask,op]
    simp only [planCode,List.mem_append,no,or_false] at used
    exact used.elim (fun h => List.mem_append_left _ (pair_code_board h))
      (fun h => List.mem_append_right _ (pair_code_board h))

private theorem offered_size {s b : Packet} (used : ask b ∈ offer s) :
    b.1 = [] ∧ (C b.2).length ≤ (C s.2).length := by
  cases h : OrdinaryBalancedBackdoor.leaf s with
  | some t => simp [offer,h,ask,value] at used
  | none =>
    cases pick : choosePlan s with
    | none => simp [offer,h,pick,ask,value] at used
    | some p =>
      have selected : ask b ∈ planCode p := by simpa only [offer,h,pick] using used
      have part := plan_code_board selected
      rcases choose_cases pick with ⟨v,_,rfl⟩ | ⟨ends,_,rfl⟩
      · have side (bit : Bool) (found : b ∈ boards (restrictSection s v bit)) :
            b.1 = [] ∧ (C b.2).length ≤ (C s.2).length := by
          have hb := piece_size found
          exact ⟨hb.1,hb.2.trans (restrict_size s.2 v bit)⟩
        exact (share_members part).elim (side false) (side true)
      · have side (u v : Bool) (found : b ∈ boards (secondSide s ends.1 ends.2 u v)) :
            b.1 = [] ∧ (C b.2).length ≤ (C s.2).length := by
          have hb := piece_size found
          exact ⟨hb.1,(hb.2.trans (restrict_size (s.2.restrict ends.1 u) ends.2 v)).trans
            (restrict_size s.2 ends.1 u)⟩
        have phase (u : Bool) (sub : b ∈ pairBoards (pairAt s ends.1 ends.2 u)) :
            b.1 = [] ∧ (C b.2).length ≤ (C s.2).length :=
          (share_members sub).elim (side u false) (side u true)
        exact (List.mem_append.mp part).elim (phase false) (phase true)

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

end CanonicalResidual.OrdinaryBalancedPairBackdoor
