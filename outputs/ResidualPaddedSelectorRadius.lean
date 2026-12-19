import ResidualPaddedSelectorNative

/-! The observation budget may grow as a fixed power of the number of emitted binary links. -/
namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineDenialFusion (Query encQuery)

def RadiusBlind (q : Query) (degree : Nat) : Prop :=
  ∀ budget, budget^(degree+1) ≤ q.2.length^degree → Blind q budget

theorem power_radius (degree : Nat) (f : CNF Nat) : RadiusBlind (encode (f.length^degree+3) f) degree := by
  let r := f.length^degree+3
  have large : f.length^degree < r := by unfold r; omega
  have pos : 0 < r^degree := Nat.pow_pos (by unfold r; omega)
  have product := Nat.mul_lt_mul_of_pos_right large pos
  have strict : (encode r f).2.length^degree < r^(degree+1) := by
    rw [(counts r f).2,mul_pow,Nat.pow_succ,Nat.mul_comm (r^degree) r]
    exact product
  intro budget count
  have below : budget < r := by
    by_contra no
    have raised := Nat.pow_le_pow_left (Nat.le_of_not_gt no) (degree+1)
    exact Nat.not_lt_of_ge (raised.trans count) strict
  exact encode_blind r budget below f

private def budgetFor (degree : Nat) (f : CNF Nat) : Nat := (if admissible f then f.length else 2)^degree

def radiusPrepare (degree : Nat) (f : CNF Nat) : Query := prepare (budgetFor degree f) f

private theorem unaryPower_poly (degree : Nat) : ComputableInPolyTime (fun n : Nat => n^degree) encUnary encUnary := by
  induction degree with
  | zero => exact const 1
  | succ degree ih => exact unary_mul' ih id'

theorem radiusPrepare_poly (degree : Nat) : ComputableInPolyTime (radiusPrepare degree) encCNF encQuery := by
  let count := admissible_poly.ite (length_list BatchBinary.encRow) (const 2)
  have budget := (unaryPower_poly degree).comp count
  exact prepare_uniform_poly.comp (budget.prod id')

theorem radiusPrepare_blind (degree : Nat) (f : CNF Nat) : RadiusBlind (radiusPrepare degree f) degree := by
  by_cases ok : admissible f = true
  · rw [radiusPrepare,budgetFor,prepare,ite_eq_left ok,ite_eq_left ok]
    exact power_radius degree f
  · rw [radiusPrepare,budgetFor,prepare,ite_eq_right ok,ite_eq_right ok]
    exact power_radius degree ([[(0,true)],[(0,false)]] : CNF Nat)

def RadiusSAT (degree : Nat) : Set Query := {q |
  (∀ e ∈ q.1, e.vars.length ≤ 3) ∧ (∀ c ∈ q.2, c.length = 2) ∧ RadiusBlind q degree ∧
    AffineClauseVolume.Satisfiable q}

theorem power_radius_hard (degree : Nat) : NPHard encQuery (RadiusSAT degree) := ThreeSAT_npComplete.2.trans
  ⟨radiusPrepare degree,radiusPrepare_poly degree,fun f => by
    have fit := prepare_limited (budgetFor degree f) f
    have same := prepare_sat (budgetFor degree f) f
    exact ⟨fun yes => ⟨fit.1,fit.2.1,radiusPrepare_blind degree f,same.mpr yes⟩,fun accept => same.mp accept.2.2.2⟩⟩

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.power_radius
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.power_radius_hard
