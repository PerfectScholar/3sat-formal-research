import ResidualNAEQuadraticSignedBalanceFourPortObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction

open Cslib.Logic.PL
open Constraint (Balances HoldsBalances)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

/-- The higher labels are identified with the first label. The first
four coordinates, and therefore all four-port patterns, survive. -/
def collapseFour (x : Nat) : Nat := if x<4 then x else 0

def mixedWidth (n : Nat) (a : Nat→Bool) : Prop := ∃ i<n,a 0≠a i

theorem collapse_scope (x : Nat) : collapseFour x<4 := by
  by_cases h : x<4 <;> simp [collapseFour,h]

theorem mixed_restriction (n : Nat) (enough : 4≤n) (a : Nat→Bool) :
    mixedWidth n (a ∘ collapseFour)↔FourPortObstruction.mixed a := by
  constructor
  · rintro ⟨i,_,diff⟩
    have read : a 0≠a (collapseFour i) := by simpa [Function.comp_apply,collapseFour] using diff
    have scope := collapse_scope i
    generalize he : collapseFour i=j at read scope
    interval_cases j <;> simp [FourPortObstruction.mixed] at read ⊢
    · exact Or.inl read
    · exact Or.inr (Or.inl read)
    · exact Or.inr (Or.inr read)
  · intro h
    rcases h with h|h|h
    · exact ⟨1,by omega,by simpa [Function.comp_apply,collapseFour] using h⟩
    · exact ⟨2,by omega,by simpa [Function.comp_apply,collapseFour] using h⟩
    · exact ⟨3,by omega,by simpa [Function.comp_apply,collapseFour] using h⟩

def moveRow (r : Vertices) : Vertices := r.map fun l=>(collapseFour l.1,l.2)
def moveBank (rs : Balances) : Balances := rs.map moveRow

theorem move_tally (a : Nat→Bool) (r : Vertices) :
    tally a (moveRow r)=tally (a ∘ collapseFour) r := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    change tally a ((collapseFour l.1,l.2)::moveRow r)=_
    rw [tally_cons,tally_cons,ih]
    rfl

theorem move_exact (a : Nat→Bool) (rs : Balances) :
    HoldsBalances a (moveBank rs)↔HoldsBalances (a ∘ collapseFour) rs := by
  simp only [moveBank,HoldsBalances,List.forall_mem_map,move_tally]

theorem moved_scope (rs : Balances) (r : Vertices) (rm : r∈moveBank rs)
    (l : Vertex) (lm : l∈r) : l.1<4 := by
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp lm
  exact collapse_scope l.1

/-- At every width at least four, NAE cannot be expressed by a conjunction
of signed balance rows evaluated directly on the prescribed assignment. -/
theorem no_wide_bank (n : Nat) (enough : 4≤n) (rs : Balances) :
    ¬∀ a : Nat→Bool,HoldsBalances a rs↔mixedWidth n a := by
  intro encoding
  apply FourPortObstruction.no_same_label_bank (moveBank rs) (moved_scope rs)
  intro a
  exact (move_exact a rs).trans ((encoding (a ∘ collapseFour)).trans (mixed_restriction n enough a))

#print axioms mixed_restriction
#print axioms move_exact
#print axioms no_wide_bank

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction
