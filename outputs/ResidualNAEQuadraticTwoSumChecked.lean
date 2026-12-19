import ResidualNAEQuadraticTwoSumExact

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

open DensePairs.SoftLock.PairBand (endpoints)

def agree (es : List Coupling) (l : Layout) (b c : Block) : Bool :=
  (keys b).all fun p => (keys c).all fun q => bias es p q == rate l p q

def verify (es : List Coupling) (l : Layout) (bs : List Block) : Bool :=
  (pairs bs).all fun bc => agree es l bc.1 bc.2

theorem verify_iff (es : List Coupling) (l : Layout) (bs : List Block) :
    verify es l bs = true ↔ Separated es l bs := by
  induction bs with
  | nil => simp [verify,Separated,pairs,tails]
  | cons b bs ih =>
    have step : verify es l (b::bs) = ((bs.all (agree es l b)) && verify es l bs) := by
      simp only [verify,pairs_cons,List.all_append,List.all_map,Function.comp_def]
    rw [step,Bool.and_eq_true_iff,ih]
    unfold Separated
    rw [List.pairwise_cons]
    simp [agree,List.all_eq_true,beq_iff_eq]

def decideWith (es : List Coupling) (l : Layout) (bs : List Block) (t : Int) : Option Bool :=
  if verify es l bs then some (reaches es l bs t) else none

theorem decide_with_exact {es : List Coupling} {l : Layout} {bs : List Block} {t : Int} {out : Bool}
    (nd : (endpoints (vertices bs)).Nodup) (h : decideWith es l bs t = some out) :
    out = true ↔ ∃ a, defectEnergy es (vertices bs) a ≤ t := by
  unfold decideWith at h
  split at h
  next ok =>
    obtain rfl := Option.some.inj h
    exact reaches_exact nd ((verify_iff es l bs).mp ok) t
  next => cases h

#print axioms verify_iff
#print axioms decide_with_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum
