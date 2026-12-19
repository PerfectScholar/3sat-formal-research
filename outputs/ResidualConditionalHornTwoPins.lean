import ResidualConditionalHornPairDecision

namespace CanonicalResidual.ConditionalHornPairs
namespace TwoPins

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (Head clause)
open GuardedLayerCut.Bank.Horn.Branch (eraseRow)

set_option maxRecDepth 19500
set_option maxHeartbeats 3500000

/-- A satisfied source disappears. A falsified third literal leaves an unconditional pair. -/
def advanceOne (p : Occurrence) (v : Nat) (b : Bool) : Option Occurrence :=
  if survives p v b then some (p.1,p.2.filter (fun l => l.1 != v)) else none

def advance (rs : List Occurrence) (v : Nat) (b : Bool) : List Occurrence :=
  rs.filterMap (fun p => advanceOne p v b)

private theorem advance_emit {r : Row} (small : r.length ≤ 3) (v : Nat) (b : Bool) :
    raw (CNF.restrict [r] v b) = advance (emit r) v b := by
  by_cases on : (v,b) ∈ r
  · rw [show CNF.restrict [r] v b = [] by simp [CNF.restrict,on]]
    symm
    apply List.filterMap_eq_nil_iff.mpr
    intro p used
    have miss : survives p v b ≠ true := fun h => ((survivors used).mp h).1 on
    simp [advanceOne,miss]
  · rw [show CNF.restrict [r] v b = [eraseRow [v] r] by
      simpa [CNF.restrict,on,decide_not] using congrArg (fun q : Row => [q]) (restrict_erase on)]
    simp only [raw,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
    · rfl
    · by_cases xv : x.1 = v <;> simp [eraseRow,emit,advance,xv]
    · have hx : x ≠ (v,b) := fun eq => on (by simp [eq])
      have hy : y ≠ (v,b) := fun eq => on (by simp [eq])
      by_cases xv : x.1 = v <;> by_cases yv : y.1 = v <;>
        simp [eraseRow,emit,advance,advanceOne,survives,away,xv,yv]
    · have hx : x ≠ (v,b) := fun eq => on (by simp [eq])
      have hy : y ≠ (v,b) := fun eq => on (by simp [eq])
      have hz : z ≠ (v,b) := fun eq => on (by simp [eq])
      by_cases xv : x.1 = v <;> by_cases yv : y.1 = v <;> by_cases zv : z.1 = v <;>
        simp [eraseRow,emit,advance,advanceOne,survives,away,Option.filter,xv,yv,zv,hx,hy,hz]
    · simp at small
      omega

theorem raw_restrict {f : Rows} (small : ∀ r ∈ f,r.length ≤ 3) (v : Nat) (b : Bool) :
    raw (f.restrict v b) = advance (raw f) v b := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    calc
      raw (CNF.restrict (r :: rest) v b) =
          raw (CNF.restrict [r] v b) ++ raw (CNF.restrict rest v b) := by
        rw [show r :: rest = [r] ++ rest by rfl,TrailRestriction.restrict_append]
        exact List.flatMap_append
      _ = advance (raw (r :: rest)) v b := by
        rw [advance_emit (small r List.mem_cons_self),ih (fun q h => small q (List.mem_cons_of_mem _ h))]
        exact (List.filterMap_append ..).symm

theorem recorded_restrict {f : Rows} (small : ∀ r ∈ f,r.length ≤ 3) (v : Nat) (b : Bool) :
    recorded (f.restrict v b) = advance (recorded f) v b := by
  simp only [recorded,raw_restrict small]
  induction raw f with
  | nil => rfl
  | cons p rest ih =>
    have same : advanceOne (normalize p) v b = (advanceOne p v b).map normalize := by
      simp only [advanceOne,normalize_survives]
      split <;> rfl
    change (advance (p :: rest) v b).map normalize = advance (normalize p :: rest.map normalize) v b
    simp only [advance,List.filterMap_cons,same]
    unfold advance at ih
    rw [← ih]
    cases advanceOne p v b <;> rfl

#print axioms raw_restrict
#print axioms recorded_restrict

end TwoPins
end CanonicalResidual.ConditionalHornPairs
