import ResidualChainMatchingPigeonhole
import ResidualChainMatchingNative
import ResidualUnitCutWidthPigeonhole

namespace CanonicalResidual.ChainMatching.Controls

open Cslib.Logic.PL
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open SemanticSupport.ChoiceMatching (decideMatch decideMatch_exact)

set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem pigeonhole_rejected : reject (pigeonhole 6 5) = true := by decide +kernel

theorem pigeonhole_comparison :
    solve (pigeonhole 6 5) = some false ∧
      ∀ g, UnitCutWidth.Scheduled 2 (pigeonhole 6 5) g → UnitCutWidth.cutReject g [] = false := by
  refine ⟨by simp [solve,pigeonhole_rejected],fun _ path => ?_⟩
  exact UnitCutWidth.pigeonhole_cut_barrier (by decide) path

private def carrier (i j : Nat) : Nat := 16*i+j

private def ticket (i j : Nat) : Nat := 16*i+8+j

private def crowded : CNF Nat := family 3 2 carrier ticket

private def omitted : Clause Nat := [(ticket 0 0,false),(ticket 1 0,false)]

def one_missing : CNF Nat := crowded.filter (· != omitted)

private def sharedSeat (v : Nat) : Bool := [0,16,32,33,8,24,41].contains v

theorem missing_pair_changes_answer :
    demands one_missing = demands crowded ∧ reject crowded = true ∧
      aligned one_missing (demands one_missing) = false ∧ one_missing.Satisfiable := by
  have same : demands one_missing = demands crowded := by decide +kernel
  have distinct : DistinctCarrier 3 2 carrier := by
    intro i hi j hj i' hi' j' hj' eq
    dsimp [carrier] at eq
    omega
  have check : aligned one_missing (demands one_missing) = false := by decide +kernel
  have model : one_missing.eval sharedSeat = true := by decide +kernel
  exact ⟨same,family_rejects distinct (by decide),check,⟨sharedSeat,model⟩⟩

private def switch (r : Clause Nat) : Clause Nat :=
  if r == sourceClause (carrier 1 0,ticket 1 0,carrier 1 1) then
    sourceClause (carrier 1 0,ticket 1 1,carrier 1 1)
  else if r == sourceClause (carrier 1 1,ticket 1 1,carrier 1 2) then
    sourceClause (carrier 1 1,ticket 1 0,carrier 1 2)
  else r

def changed_order : CNF Nat := crowded.map switch

private theorem order_demands :
    demands changed_order = [[9,8],[24,25],[41,40]] ∧ demands crowded = [[9,8],[25,24],[41,40]] := by
  decide +kernel

theorem changed_order_boundary : ¬ changed_order.Satisfiable ∧ reject changed_order = false := by
  have no : decideMatch (allocation (demands crowded)) = false := by decide +kernel
  have validated : aligned changed_order (demands crowded) = true := by decide +kernel
  have declined : aligned changed_order (demands changed_order) = false := by decide +kernel
  refine ⟨?_,by simp [reject,declined]⟩
  rintro ⟨a,model⟩
  have present := demands_sound model
  rw [order_demands.1] at present
  have these : ∀ xs ∈ demands crowded, ∃ x ∈ xs,a x = true := by
    rw [order_demands.2]
    intro xs used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact present _ (by simp)
    · obtain ⟨x,hx,on⟩ := present [24,25] (by simp)
      refine ⟨x,?_,on⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      exact hx.elim Or.inr Or.inl
    · exact present _ (by simp)
  have yes := (decideMatch_exact _).mpr (aligned_matchable validated model these)
  exact Bool.false_ne_true (no.symm.trans yes)

end CanonicalResidual.ChainMatching.Controls
