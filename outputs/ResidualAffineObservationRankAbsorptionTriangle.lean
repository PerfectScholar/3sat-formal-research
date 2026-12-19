import ResidualAffineObservationRankAbsorption

/-! A repeated odd-parity triangle promotes its Boolean denial to one pin
even in a larger affine context. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query pin_holds)
open AffineRows (Eqn Equations)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

def triangleBoard (x y z w : Nat) : Equations :=
  [⟨[x,y,z],true⟩,⟨[x,z,w],true⟩,⟨[y,z,w],true⟩]

def triangleDenial (x y z : Nat) : Clause Nat := [(x,false),(y,false),(z,false)]

private theorem oddTriangle (a b c d : Bool) :
    a + (b + (c + 0)) = true → a + (c + (d + 0)) = true → b + (c + (d + 0)) = true →
      a = b ∧ b = d ∧ c = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem triangle_board_exact (a : Assignment) (x y z w : Nat)
    (valid : (triangleBoard x y z w).Holds a) : a x = a y ∧ a y = a w ∧ a z = true := by
  have first := valid ⟨[x,y,z],true⟩ (by simp [triangleBoard])
  have second := valid ⟨[x,z,w],true⟩ (by simp [triangleBoard])
  have third := valid ⟨[y,z,w],true⟩ (by simp [triangleBoard])
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at first second third
  exact oddTriangle (a x) (a y) (a z) (a w) first second third

theorem triangle_denial_iff {F : Equations} {x y z w : Nat} {a : Assignment}
    (triangle : triangleBoard x y z w ⊆ F) (valid : F.Holds a) :
    (triangleDenial x y z).eval a = true ↔ a x = false := by
  obtain ⟨equal,_,forced⟩ := triangle_board_exact a x y z w (fun e he => valid e (triangle he))
  unfold triangleDenial
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,forced,← equal]
  cases a x <;> decide

theorem triangle_promotes {q : Query} {x y z w : Nat}
    (triangle : triangleBoard x y z w ⊆ q.1)
    (clause : triangleDenial x y z ∈ q.2)
    {a : Assignment} (board : (RankOneClosure.close q).1.Holds a) :
    a x = false := by
  have stable := RankOneClosure.close_stable q
  have base := stable.1 a board
  have localSource : RankOneClosure.Local q.1 (triangleDenial x y z) :=
    ⟨AffineClauseLearning.pin (x,false),fun b model =>
      (pin_holds b (x,false)).trans (triangle_denial_iff triangle model).symm⟩
  have accepted := stable.2 _ clause (RankOneClosure.local_mono stable.1 localSource) a board
  exact (triangle_denial_iff triangle base).mp accepted

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed