import ResidualNAEQuadraticCliqueDensePairsPortBlock

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Iteration (evalInteger)
open Recover
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (expand)

set_option maxHeartbeats 4500000

private def probeAssignment (u v : Nat) (b c : Bool) (x : Nat) : Bool :=
  if x = u then b else if x = v then c else false

def edgeDifference (u v : Nat) (f : (Nat → Bool) → Int) : Int :=
  f (probeAssignment u v false false) + f (probeAssignment u v true true) -
    f (probeAssignment u v true false) - f (probeAssignment u v false true)

private theorem difference_row {u v : Nat} (keyOrder : u < v) {r : Coupling} (rowOrder : r.1.1 < r.1.2) :
    edgeDifference u v (fun a => intSpin (a r.1.1 == a r.1.2) r.2) =
      4 * (if r.1 = (u,v) then r.2 else 0) := by
  have key : r.1 = (u,v) ↔ r.1.1 = u ∧ r.1.2 = v := by simp [Prod.ext_iff]
  simp only [edgeDifference,key,probeAssignment]
  by_cases a : r.1.1 = u <;> by_cases b : r.1.1 = v <;>
    by_cases c : r.1.2 = u <;> by_cases d : r.1.2 = v
  all_goals try omega
  all_goals simp [a,b,c,d,intSpin]
  all_goals omega

theorem edge_difference {u v : Nat} (order : u < v) (xs : List Coupling)
    (sorted : ∀ r ∈ xs, r.1.1 < r.1.2) :
    edgeDifference u v (evalInteger xs) = 4 * keySum xs (u,v) := by
  induction xs with
  | nil => simp [edgeDifference,evalInteger,keySum]
  | cons r rs ih =>
    have tail := ih (fun s hs => sorted s (List.mem_cons_of_mem r hs))
    have head := difference_row order (sorted r List.mem_cons_self)
    have read (a : Nat → Bool) : evalInteger (r::rs) a =
        intSpin (a r.1.1 == a r.1.2) r.2 + evalInteger rs a := rfl
    simp only [edgeDifference,read,keySum,List.map_cons,List.sum_cons] at tail head ⊢
    linear_combination head + tail

theorem transport_score (ps : CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Table)
    (e : Energy) (a : Nat → Bool) :
    evalInteger (Budget.transport ps e).2 a - (Budget.transport ps e).1 =
      evalInteger e.2 (expand ps a) - e.1 := by
  have val := PairBoundary.transported_value ps e.2 a
  change evalInteger e.2 (expand ps a) = evalInteger (Budget.transport ps e).2 a -
    (Budget.transport ps (0,e.2)).1 at val
  have shift : (Budget.transport ps e).1 = e.1 + (Budget.transport ps (0,e.2)).1 := by
    simp only [Budget.transport,Budget.install,sub_eq_add_neg,zero_add]
  rw [shift]
  omega

theorem normalize_score (e : Energy) (a : Nat → Bool) :
    evalInteger (Budget.normalize e).2 a - (Budget.normalize e).1 = evalInteger e.2 a - e.1 := by
  have identity : expand [] a = a := by
    funext v
    simp [expand,CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.lookup]
  simpa only [Budget.normalize,identity] using transport_score [] e a

theorem key_at_row {e : Energy} (canon : Fixed.Canonical e.2) {r : Coupling} (seen : r ∈ e.2) :
    keySum e.2 r.1 = r.2 := by
  have sorted := (canon.2 r seen).1
  have read := normalized_key (fun r hr => (canon.2 r hr).1) sorted
  rw [Fixed.normalize_id canon] at read
  have found := Recover.find_key (key := Prod.fst) canon.1 seen
  have k : edge r.1.1 r.1.2 = r.1 := by simp [edge,sorted.le]
  rw [TwoClasses.lookupWeight,k,found] at read
  exact read.symm

theorem support_of_scaled_score {source ordinary : Energy} (canon : Fixed.Canonical source.2)
    {d : Int} (positive : d ≠ 0)
    (score : ∀ a, evalInteger ordinary.2 a - ordinary.1 = d * (evalInteger source.2 a - source.1)) :
    (source.2.map Prod.fst) ⊆ ((Budget.normalize ordinary).2.map Prod.fst) := by
  intro key seen
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
  let dst := Budget.normalize ordinary
  let u := r.1.1
  let v := r.1.2
  have order : u < v := (canon.2 r hr).1
  have affine (a : Nat → Bool) : evalInteger dst.2 a - dst.1 =
      d * (evalInteger source.2 a - source.1) := (normalize_score _ a).trans (score a)
  have delta : edgeDifference u v (evalInteger dst.2) = d * edgeDifference u v (evalInteger source.2) := by
    unfold edgeDifference
    linear_combination affine (probeAssignment u v false false) + affine (probeAssignment u v true true) -
      affine (probeAssignment u v true false) - affine (probeAssignment u v false true)
  rw [edge_difference order dst.2 (fun r h => ((Fixed.normalize_canonical _).2 r h).1),
    edge_difference order source.2 (fun r h => (canon.2 r h).1)] at delta
  change 4 * keySum dst.2 r.1 = d * (4 * keySum source.2 r.1) at delta
  rw [key_at_row canon hr] at delta
  by_contra off
  have gone : keySum dst.2 r.1 = 0 :=
    key_sum_none (fun row member eq => off (List.mem_map.mpr ⟨row,member,eq⟩))
  rw [gone,Int.mul_zero] at delta
  exact mul_ne_zero positive (mul_ne_zero (by decide : (4 : Int) ≠ 0) (canon.2 r hr).2) delta.symm

theorem rows_of_scaled_score {source ordinary : Energy} (canon : Fixed.Canonical source.2)
    {d : Int} (positive : d ≠ 0)
    (score : ∀ a, evalInteger ordinary.2 a - ordinary.1 = d * (evalInteger source.2 a - source.1)) :
    source.2.length ≤ (Budget.normalize ordinary).2.length := by
  simpa only [List.length_map] using
    canon.1.length_le_of_subset (support_of_scaled_score canon positive score)

theorem eval_of_port_agreement {ports : List Nat} {rows : List Coupling} (root : Nat)
    (onPorts : ∀ r ∈ rows, r.1.1 ∈ ports ∧ r.1.2 ∈ ports) {a b : Nat → Bool}
    (same : ∀ v ∈ ports, (a v ^^ a root) = (b v ^^ b root)) : evalInteger rows a = evalInteger rows b := by
  rw [← PortPartition.orient_value root a rows,← PortPartition.orient_value root b rows]
  unfold evalInteger
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨l,h⟩ := onPorts r hr
  simp only [PortPartition.orient,same r.1.1 l,same r.1.2 h]

#print axioms edge_difference
#print axioms support_of_scaled_score
#print axioms rows_of_scaled_score
#print axioms eval_of_port_agreement

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
