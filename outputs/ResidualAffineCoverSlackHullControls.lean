import ResidualAffineCoverSlackHull
import ResidualAffineCoverMultiplicityControls

namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineCoverLeaf (Query SAT)
open AffineClauseLearning (pin)
open AffineCoverMultiplicity (hits tally pairs precision)
open AffineCoverMultiplicity.Controls (ambiguous ambiguous_unsat)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open SmallCoverage (mass)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (value indicator)

set_option maxHeartbeats 8500000
set_option maxRecDepth 19000

def splitOn (v : Nat) (d : Equations) : List Equations :=
  [pin (v,false)::d,pin (v,true)::d]

def extra (b : Bool) (n : Nat) : Equations :=
  ⟨[0,1],!b⟩ :: (List.range n).map fun i => ⟨[i+2],false⟩

def lifted (b : Bool) (n : Nat) : Query :=
  ([],(ambiguous b).2.flatMap (splitOn (n+2)) ++ [extra b n])

private theorem split_value (v : Nat) (a : Assignment) (d : Equations) :
    hits a (splitOn v d) = hits a [d] := by
  classical
  cases hv : a v <;> by_cases on : d.Holds a <;>
    simp [splitOn,hits,tally,PairHalf.holds_cons,AffineClauseVolume.pin_holds,hv,on]

private theorem hits_append (a : Assignment) (xs ys : List Equations) :
    hits a (xs ++ ys) = hits a xs + hits a ys := by
  classical
  simp only [hits,tally,List.map_append,List.sum_append]

private theorem splits_value (v : Nat) (a : Assignment) (ds : List Equations) :
    hits a (ds.flatMap (splitOn v)) = hits a ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,hits_append,split_value,ih]
    exact (hits_append a [d] ds).symm

theorem lifted_count (b : Bool) (n : Nat) (a : Assignment) :
    hits a (lifted b n).2 = hits a (ambiguous b).2 + hits a [extra b n] := by
  simp only [lifted,hits_append,splits_value]

private theorem add_false (b : Bool) : b + false = b := by cases b <;> rfl

theorem positive_learns_parity (n : Nat) (a : Assignment) (learned : (envelope 1 (lifted true n)).Holds a) :
    a 0 + a 1 = false := by
  have law : ∀ x, value x (table 1 (lifted true n)) ≠ 0 →
      AffineSystem.Holds ([⟨[0,1],false⟩] : Equations) x := by
    intro x nonzero
    by_contra no
    have h : ¬ x 0 + x 1 = false := by
      simpa [AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false,add_false] using no
    have two : hits x (ambiguous true).2 = 2 := by
      classical
      cases hx : x 0 <;> cases hy : x 1 <;> simp [hx,hy,Bool.add_eq_xor] at h ⊢
      all_goals simp [ambiguous,hits,tally,AffineSystem.Holds,AffineEquation.Holds,hx,hy,
        Bool.zero_eq_false,Bool.add_eq_xor]
    have off : ¬ (extra true n).Holds x := by
      intro covers
      have first := (PairHalf.holds_cons ..).mp covers
      exact h (by simpa [extra,AffineEquation.Holds,Bool.zero_eq_false,add_false] using first.1)
    have zero : hits x [extra true n] = 0 :=
      (AffineCoverMultiplicity.hits_zero ..).mpr (by simpa only [List.forall_mem_singleton] using off)
    rw [table_value,lifted_count,two,zero] at nonzero
    norm_num at nonzero
  simpa [AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false,add_false] using
    envelope_least 1 (lifted true n) law a learned

theorem lifted_negative (n : Nat) : ¬ SAT (lifted false n) := by
  rintro ⟨a,base,avoid⟩
  refine ambiguous_unsat ⟨a,base,fun d hd on => ?_⟩
  let v := n+2
  have here : pin (v,a v)::d ∈ splitOn v d := by cases a v <;> simp [splitOn]
  have occurs : pin (v,a v)::d ∈ (lifted false n).2 :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,hd,here⟩)
  exact avoid (pin (v,a v)::d) occurs ((PairHalf.holds_cons ..).mpr
    ⟨(AffineClauseVolume.pin_holds ..).mpr rfl,on⟩)

def profile (q : Query) : List Nat × List Nat :=
  (q.2.map (fun d => mass (precision q) (q.1,d)),
    (pairs q.2).map (fun d => mass (precision q) (q.1,d.1 ++ d.2)))

theorem lifted_profiles : profile (lifted true 10) = profile (lifted false 10) := by
  decide +kernel

#print axioms lifted_count
#print axioms positive_learns_parity
#print axioms lifted_negative
#print axioms lifted_profiles

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Controls
