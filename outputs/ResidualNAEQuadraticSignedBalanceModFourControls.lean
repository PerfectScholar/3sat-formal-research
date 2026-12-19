import ResidualNAEQuadraticSignedBalanceModFour

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFour.Controls

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def repeatRows (d : Nat) (r : Vertices) : Vertices := (List.replicate d r).flatten

theorem flatten_tally (a : Nat→Bool) (rs : Balances) :
    tally a rs.flatten=(rs.map (tally a)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.flatten_cons,tally_append,ih]

theorem repeat_tally (a : Nat→Bool) (d : Nat) (r : Vertices) :
    tally a (repeatRows d r)=(d:Int)*tally a r := by
  induction d with
  | zero => simp [repeatRows,tally]
  | succ d ih =>
    unfold repeatRows at *
    rw [List.replicate_succ,List.flatten_cons,tally_append,ih]
    push_cast
    ring

theorem regular_obstruction (rs : Balances) (r : Vertices) (d : Nat)
    (positive : 0<d) (odd : r.length%2=1) (allEven : ∀ q∈rs,q.length%2=0)
    (same : rs.flatten.Perm (repeatRows d r)) : ¬∃ a,HoldsBalances a rs := by
  rintro ⟨a,fit⟩
  have localZero : ∀ q∈rs,tally a q=0 := fun q qm=>even_zero a q (allEven q qm) (fit q qm)
  have total : (rs.map (tally a)).sum=0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hx
    exact localZero q qm
  have eq := tally_permuted a same
  rw [flatten_tally,repeat_tally,total] at eq
  have nonzero : (d:Int)≠0 := by omega
  have zero : tally a r=0 := (mul_eq_zero.mp eq.symm).resolve_left nonzero
  unfold tally at zero
  omega

def lits (ns : List Nat) : Vertices := ns.map (fun v=>(v,true))
def points : Vertices := lits [1,2,3,4,5,6,7]

def complements : Balances :=
  [[4,5,6,7],[2,3,6,7],[2,3,4,5],[1,3,5,7],[1,3,4,6],[1,2,5,6],[1,2,4,7]].map lits

def abstractState : Feedback.State :=
  ([1,2,3,4,5,6,7].map (fun v=>((v,v),false)),complements)

theorem regular : complements.flatten.Perm (repeatRows 4 points) := by decide +kernel

theorem exact_impossible : ¬∃ a,HoldsBalances a complements := by
  apply regular_obstruction complements points 4 (by decide) (by decide) ?_ regular
  intro r rm
  simp [complements] at rm
  rcases rm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem affine_consistent : XORSAT.solve (AffineProjection.system abstractState)=true := by decide +kernel

theorem old_fixed : AffineFeedback.improve [1,2,3,4,5,6,7] abstractState=some abstractState := by decide +kernel

theorem modular_rejection : ModFour.consistent abstractState=false := by decide +kernel

#print axioms regular_obstruction
#print axioms regular
#print axioms exact_impossible
#print axioms affine_consistent
#print axioms old_fixed
#print axioms modular_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFour.Controls



