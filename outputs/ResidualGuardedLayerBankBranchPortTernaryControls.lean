import ResidualGuardedLayerBankBranchPortTernaryBinary
import ResidualGuardedLayerBankBranchPortTernaryBridge

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.Controls

open Cslib.Logic.PL
open GuardedCoreProjection (Projects)

set_option maxHeartbeats 4000000

def triple (bit : Bool) : Clause Nat := [(0,true),(1,true),(2,bit)]
def paired (flip : Bool) : CNF Nat := [triple true,triple !flip]
def resolved : CNF Nat := [[(0,true),(1,true)]]

theorem same_supports : (paired false).map (List.map Prod.fst) = (paired true).map (List.map Prod.fst) := rfl

private theorem paired_rows (flip : Bool) : ∀ r ∈ paired flip,r.length ≤ 3 ∧ (r.map Prod.fst).Nodup := by
  intro r used
  simp only [paired,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp [triple]

theorem both_decline (flip : Bool) : eligible (interfaces (panel (paired flip))) = false := by
  cases flip <;> decide +kernel

theorem recovered_pair (flip : Bool) : vetoRows (summaries (paired flip)) = paired flip :=
  recovers_source_of_rows (paired_rows flip)

theorem opposite_combines (a : Assignment) :
    (vetoRows (summaries (paired true))).eval a = true ↔ resolved.eval a = true := by
  rw [recovered_pair]
  simpa only [paired,triple,resolved,opposite,Bool.not_true,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    Bool.and_eq_true] using pair_resolvent (0,true) (1,true) (2,true) a

theorem same_cannot_combine_binary (g : CNF Nat) (names : Names) (short : Binary g) :
    ¬ ∀ a,(vetoRows (summaries (paired false))).eval a = true ↔ Projects g names a := by
  rw [recovered_pair]
  simpa only [paired,Bool.not_false,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_self] using
    (no_exact_binary (r := triple true) (by rfl) (by decide) g names short)

def cube : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

private theorem cube_rows : ∀ r ∈ cube,r.length = 3 ∧ (r.map Prod.fst).Nodup := by
  intro r used
  simp only [cube,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cube_no_model : ¬ (vetoRows (summaries cube)).Satisfiable := by
  rw [recovers_source_of_rows (fun r used => ⟨(cube_rows r used).1.le,(cube_rows r used).2⟩)]
  rintro ⟨a,fit⟩
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [cube,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,h₂] at fit

theorem cube_local_relaxations (encode : Clause Nat → CNF Nat) (visible : Clause Nat → Names)
    (narrow : ∀ r ∈ cube,Binary (encode r))
    (sound : ∀ r ∈ cube,∀ a,r.eval a = true → Projects (encode r) (visible r) a) :
    ∀ a r,r ∈ cube → Projects (encode r) (visible r) a :=
  independent_binary_relaxations cube_rows encode visible narrow sound

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.Controls
