import ResidualNAEQuadraticSignedBalanceWidePortParityBankEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

/-- Every sufficiently large independent doubled block can be removed.
The parity is determined by the total half-width, including surplus pairs. -/
theorem surplus_exact_count (n k c : Nat) (even : n%2=0) (room : n/2≤k+1) (bound : c≤n) :
    admissible n k c↔c%2=(n/2+k)%2 := by
  constructor
  · rintro ⟨j,_,fit⟩
    have h := abs_le.mp fit
    omega
  · intro parity
    refine ⟨(n/2+k-c)/2,by omega,?_⟩
    apply abs_le.mpr
    omega

theorem attainable (hs : Vertices) (a : Nat→Bool) (j : Nat)
    (distinct : (hs.map Prod.fst).Nodup) (room : j≤hs.length) :
    ∃ b : Nat→Bool,(∀ x∉hs.map Prod.fst,b x=a x) ∧ hs.countP (Literal.eval b)=j := by
  induction hs generalizing a j with
  | nil =>
    have z : j=0 := by simpa using room
    exact ⟨a,fun _ _=>rfl,by simp [z]⟩
  | cons l hs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    let want : Bool := j != 0
    let value := if want then l.2 else !l.2
    let start := Function.update a l.1 value
    obtain ⟨b,same,count⟩ := ih start (j-1) nd (by simp only [List.length_cons] at room; omega)
    have atHead : b l.1=value := (same l.1 fresh).trans (Function.update_self _ _ _)
    have eval : l.eval b=want := by
      rcases l with ⟨v,s⟩
      cases s <;> cases hw : want <;> simp [Literal.eval,value,hw] at atHead ⊢ <;> simp [atHead]
    refine ⟨b,?_,?_⟩
    · intro x outside
      have xt : x∉hs.map Prod.fst := fun xm=>outside (List.mem_cons_of_mem _ xm)
      have ne : x≠l.1 := fun eq=>outside (List.mem_cons.mpr (Or.inl eq))
      exact (same x xt).trans (Function.update_of_ne ne _ _)
    · simp only [List.countP_cons,eval,count,want]
      by_cases h : j=0
      · simp [h]
      · simp [h]
        omega

def equation (core helpers : Vertices) : Eqn :=
  Bank.equation (core,AffineProjection.odd (core.length/2+helpers.length))

theorem target_odd (n : Nat) : target (AffineProjection.odd n)=n%2 := by
  by_cases h : n%2=1
  · simp [target,AffineProjection.odd,h]
  · have z : n%2=0 := by omega
    simp [target,AffineProjection.odd,z]

theorem equation_exact (core helpers : Vertices) (a : Nat→Bool) :
    (equation core helpers).Holds a↔
      (core.countP (Literal.eval a))%2=(core.length/2+helpers.length)%2 := by
  rw [equation,Bank.equation_exact,target_odd]

/-- The doubled helpers may have arbitrary signed, mutually distinct labels.
They are the only labels changed by the exact extension. -/
theorem local_exact (r core helpers : Vertices) (a : Nat→Bool)
    (shape : r.Perm (core++helpers++helpers))
    (distinct : (helpers.map Prod.fst).Nodup)
    (apart : ∀ l∈core,l.1∉helpers.map Prod.fst)
    (even : core.length%2=0) (room : core.length/2≤helpers.length+1) :
    (∃ b : Nat→Bool,(∀ x∉helpers.map Prod.fst,b x=a x) ∧ |tally b r|≤1)↔
      (equation core helpers).Holds a := by
  rw [equation_exact,←surplus_exact_count core.length helpers.length _ even room (List.countP_le_length ..)]
  constructor
  · rintro ⟨b,same,fit⟩
    have count := Padding.count_agree core b a (fun l lm=>same _ (apart l lm))
    refine ⟨helpers.countP (Literal.eval b),List.countP_le_length ..,?_⟩
    rw [tally_permuted b shape] at fit
    unfold tally at fit
    simp only [List.length_append,List.countP_append,count] at fit
    have eq : (2:Int)*((core.countP (Literal.eval a)+helpers.countP (Literal.eval b)+helpers.countP (Literal.eval b):Nat):Int)-
      (core.length+helpers.length+helpers.length:Nat)=
      2*((core.countP (Literal.eval a)+2*helpers.countP (Literal.eval b):Nat):Int)-
      (core.length+2*helpers.length:Nat) := by omega
    rwa [eq] at fit
  · rintro ⟨j,jh,fit⟩
    obtain ⟨b,same,read⟩ := attainable helpers a j distinct jh
    have count := Padding.count_agree core b a (fun l lm=>same _ (apart l lm))
    refine ⟨b,same,?_⟩
    rw [tally_permuted b shape]
    unfold tally
    simp only [List.length_append,List.countP_append,read,count]
    have eq : (2:Int)*((core.countP (Literal.eval a)+j+j:Nat):Int)-(core.length+helpers.length+helpers.length:Nat)=
      2*((core.countP (Literal.eval a)+2*j:Nat):Int)-(core.length+2*helpers.length:Nat) := by omega
    rw [eq]
    exact fit

#print axioms surplus_exact_count
#print axioms attainable
#print axioms equation_exact
#print axioms local_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs
