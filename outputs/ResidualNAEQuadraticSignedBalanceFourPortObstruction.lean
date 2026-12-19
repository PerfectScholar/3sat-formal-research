import ResidualNAEQuadraticSignedBalanceTripleProjectionFixedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortObstruction

open Cslib.Logic.PL
open Constraint (Balances HoldsBalances)
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def zero : Nat→Bool := fun _=>false
def oneHot (i : Nat) : Nat→Bool := fun x=>x==i

def mixed (a : Nat→Bool) : Prop :=
  a 0≠a 1∨a 0≠a 2∨a 0≠a 3

theorem flip_sum (r : Vertices) (scope : ∀ l∈r,l.1<4) :
    tally (oneHot 0) r+tally (oneHot 1) r+tally (oneHot 2) r+tally (oneHot 3) r=
      2*tally zero r := by
  induction r with
  | nil => simp [tally]
  | cons l r ih =>
    have tail := ih (fun q qm=>scope q (List.mem_cons_of_mem _ qm))
    have loc := scope l List.mem_cons_self
    rcases l with ⟨x,b⟩
    change x<4 at loc
    have unit : sign (oneHot 0) (x,b)+sign (oneHot 1) (x,b)+
      sign (oneHot 2) (x,b)+sign (oneHot 3) (x,b)=2*sign zero (x,b) := by
      interval_cases x <;> cases b <;> decide
    simp only [tally_cons]
    omega

theorem same_parity (a b : Nat→Bool) (r : Vertices) :
    tally a r % 2=tally b r % 2 := by
  unfold tally
  omega

/-- Every balance row on four labels which holds at all four single flips
also holds at the all-zero pattern. Repeated labels and signs are allowed. -/
theorem one_flip_forces_zero (r : Vertices) (scope : ∀ l∈r,l.1<4)
    (h0 : |tally (oneHot 0) r|≤1) (h1 : |tally (oneHot 1) r|≤1)
    (h2 : |tally (oneHot 2) r|≤1) (h3 : |tally (oneHot 3) r|≤1) :
    |tally zero r|≤1 := by
  have eq := flip_sum r scope
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have p0 := same_parity (oneHot 0) zero r
  have p1 := same_parity (oneHot 1) zero r
  have p2 := same_parity (oneHot 2) zero r
  have p3 := same_parity (oneHot 3) zero r
  apply abs_le.mpr
  omega

theorem hot_mixed (i : Fin 4) : mixed (oneHot i.val) := by
  unfold mixed
  fin_cases i <;> decide +kernel

/-- The four-variable NAE relation is impossible as a conjunction of signed
balance rows confined to these four labels, even with arbitrary row lengths. -/
theorem no_same_label_bank (rs : Balances) (scope : ∀ r∈rs,∀ l∈r,l.1<4) :
    ¬∀ a : Nat→Bool,HoldsBalances a rs↔mixed a := by
  intro exactBank
  have fit (i : Fin 4) : HoldsBalances (oneHot i.val) rs := (exactBank _).mpr (hot_mixed i)
  have allZero : HoldsBalances zero rs := by
    intro r rm
    exact one_flip_forces_zero r (scope r rm) (fit 0 r rm) (fit 1 r rm) (fit 2 r rm) (fit 3 r rm)
  have no := (exactBank zero).mp allZero
  simp [mixed,zero] at no

def auxiliaryRow : Vertices := [(0,true),(1,true),(2,true),(3,true),(4,true)]

/-- A single fresh Boolean restores the missing four-port relation. -/
theorem auxiliary_exact (a : Nat→Bool) :
    (∃ b : Bool, |tally (Function.update a 4 b) auxiliaryRow|≤1)↔mixed a := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    norm_num [mixed,auxiliaryRow,tally_cons,tally,sign,Literal.eval,Bool.exists_bool,
      Function.update,h0,h1,h2,h3]

theorem projection_requires_private (rs : Balances) (scope : ∀ r∈rs,∀ l∈r,l.1<4) :
    ¬∀ a : Nat→Bool,HoldsBalances a rs↔
      ∃ b : Bool,|tally (Function.update a 4 b) auxiliaryRow|≤1 := by
  intro encoding
  exact no_same_label_bank rs scope (fun a=>(encoding a).trans (auxiliary_exact a))

#print axioms flip_sum
#print axioms one_flip_forces_zero
#print axioms no_same_label_bank
#print axioms auxiliary_exact
#print axioms projection_requires_private

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortObstruction
