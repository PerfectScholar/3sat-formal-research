import ModThreeResidueLocalShareRewrite

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share.Replay

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 8200000
set_option maxRecDepth 23200

def overlap : List Cell := [⟨0,1,2,0⟩,⟨0,1,3,1⟩]

def separated : List Cell := [⟨0,1,2,0⟩,⟨0,4,3,1⟩]

def proposed : Proposal := ((0,1),(1,1))

theorem overlap_certified : certified overlap proposed = true := by decide +kernel

theorem separated_rejected : certified separated proposed = false := by decide +kernel

theorem overlap_pick : pick overlap 0 1 = some proposed := by decide +kernel

private theorem overlap_plan : plan 5 overlap [proposed] = [(6,134)] := by
  simp only [plan,List.filter_cons,overlap_certified,ite_true,List.filter_nil,List.map_cons,List.map_nil]
  rfl

theorem overlap_shrinks :
    (assemble 5 overlap).distinctVars.length = 69 ∧
      (shareBetween 5 overlap 0 1).distinctVars.length = 68 := by
  rw [shareBetween,overlap_pick]
  unfold reduce tentative
  dsimp only [Option.toList]
  rw [overlap_plan]
  decide +kernel

private theorem separated_valid : Valid 5 separated := by
  intro k hk
  have two : k = 0 ∨ k = 1 := by change k < 2 at hk; omega
  rcases two with rfl | rfl <;> unfold Scoped <;> decide +kernel

def pin (i : Nat) : Bool := i == 1

theorem separated_pin_allowed :
    ∃ a : Nat → Bool,(∀ i < 5,a i = pin i) ∧ (assemble 5 separated).evalOne a = true := by
  apply assembled_extend separated_valid
  intro k hk
  have two : k = 0 ∨ k = 1 := by change k < 2 at hk; omega
  rcases two with rfl | rfl <;> decide +kernel

def forceShare : CNF Nat := (assemble 5 separated).relabel (representative [(6,134)])

theorem force_still_has_shape : PositiveOneInExactThreeSAT.syntaxCheck forceShare = true := by
  decide +kernel

theorem force_loses_pin :
    ¬ ∃ a : Nat → Bool,(∀ i < 5,a i = pin i) ∧ forceShare.evalOne a = true := by
  rintro ⟨a,agree,changed⟩
  let orig := a ∘ representative [(6,134)]
  have model : (assemble 5 separated).evalOne orig = true := by
    rwa [forceShare,CNF.evalOne_relabel] at changed
  have onPin (i : Nat) (fit : i < 5) : orig i = pin i := by
    have ne : ¬(6 == i) = true := by simp; omega
    simpa [orig,representative,ne] using agree i fit
  have packets := (CNF.evalOne_flatMap_eq_true_iff _ _ _).mp model
  have first := packets 0 (by decide)
  have second := packets 1 (by decide)
  have l := packet_observed first (i := 1) (by decide +kernel)
  have r := packet_observed second (i := 1) (by decide +kernel)
  change orig 6 = observed 0 (orig 0,orig 1,orig 2) 1 at l
  change orig 134 = observed 1 (orig 0,orig 4,orig 3) 1 at r
  rw [onPin 0 (by decide),onPin 1 (by decide),onPin 2 (by decide)] at l
  rw [onPin 0 (by decide),onPin 4 (by decide),onPin 3 (by decide)] at r
  have v₁ : a 134 = true := l.trans (by decide +kernel)
  have v₂ : a 134 = false := r.trans (by decide +kernel)
  exact Bool.noConfusion (v₁.symm.trans v₂)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share.Replay
