import ResidualNAEQuadraticCliqueBalance
import CslibFrontier.Computability.Complexity.Problems.Partition

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance

open Cslib.Complexity
open Iteration (Feasible)

set_option maxHeartbeats 1950000

abbrev VertexWeight := Nat × Nat

def indexed (xs : List Nat) : List VertexWeight :=
  xs.zipIdx.map (fun p => (p.2,p.1))

def weightedRow (p : VertexWeight × VertexWeight) : Coupling :=
  (edge p.1.1 p.2.1,2*(p.1.2 : Int)*(p.2.2 : Int))

def weightedRows (xs : List VertexWeight) : List Coupling := (pairs xs).map weightedRow

def diagonal (xs : List VertexWeight) : Nat := (xs.map (fun p => p.2*p.2)).sum

def signed (a : Nat → Bool) (xs : List VertexWeight) : ℚ :=
  (xs.map (fun p => (p.2 : ℚ)*spin (a p.1))).sum

def partitionEnergy (xs : List Nat) : Energy :=
  let ws := indexed xs
  (-((diagonal ws : Nat) : Int),weightedRows ws)

private theorem weighted_read (a : Nat → Bool) (ps : List (VertexWeight × VertexWeight)) :
    energyCost a (ps.map weightedRow) =
      2*(ps.map (fun p => ((p.1.2 : ℚ)*spin (a p.1.1))*((p.2.2 : ℚ)*spin (a p.2.1)))).sum := by
  induction ps with
  | nil => simp [energyCost]
  | cons p ps ih =>
    change couplingCost a (weightedRow p) + energyCost a (ps.map weightedRow) = _
    rw [ih]
    simp only [weightedRow,couplingCost,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,edge_value,
      List.map_cons,List.sum_cons]
    ring

theorem weighted_square (a : Nat → Bool) (xs : List VertexWeight) :
    energyCost a (weightedRows xs) + (diagonal xs : ℚ) = (signed a xs)^2 := by
  rw [weightedRows,weighted_read,signed]
  have same :
      (xs.map (fun p => ((p.2 : ℚ)*spin (a p.1))^2)).sum = (diagonal xs : ℚ) := by
    have square (p : VertexWeight) : ((p.2 : ℚ)*spin (a p.1))^2 = ((p.2*p.2 : Nat) : ℚ) := by
      rw [mul_pow,pow_two (spin (a p.1)),spin_sq,mul_one,pow_two,Nat.cast_mul]
    rw [show (xs.map (fun p => ((p.2 : ℚ)*spin (a p.1))^2)) =
        xs.map (fun p => ((p.2*p.2 : Nat) : ℚ)) from List.map_congr_left (fun p _ => square p)]
    simp [diagonal,List.map_map,Function.comp_def]
  simpa only [same] using pair_square (fun p : VertexWeight => (p.2 : ℚ)*spin (a p.1)) xs

private def picked (a : Nat → Bool) (xs : List VertexWeight) : List Nat :=
  (xs.filter (fun p => a p.1)).map Prod.snd

private theorem signed_selection (a : Nat → Bool) (xs : List VertexWeight) :
    signed a xs = 2*((picked a xs).sum : ℚ) - ((xs.map Prod.snd).sum : ℚ) := by
  induction xs with
  | nil => simp [signed,picked]
  | cons p xs ih =>
    change (p.2 : ℚ)*spin (a p.1) + signed a xs = _
    rw [ih]
    cases bit : a p.1 <;> simp [picked,spin,bit] <;> ring

private theorem select_sublist {xs : List VertexWeight} (unique : (xs.map Prod.fst).Nodup)
    {ys : List Nat} (inside : List.Sublist ys (xs.map Prod.snd)) : ∃ a : Nat → Bool, picked a xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := List.sublist_nil.mp inside
    exact ⟨fun _ => false,eq.symm⟩
  | cons r rs ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp unique
    have unchanged (a : Nat → Bool) (b : Bool) :
        picked (Function.update a r.1 b) rs = picked a rs := by
      unfold picked
      congr 1
      apply List.filter_congr
      intro p hp
      have ne : p.1 ≠ r.1 := by
        intro eq
        exact off (eq ▸ List.mem_map_of_mem hp)
      exact Function.update_of_ne ne b a
    rcases List.sublist_cons_iff.mp inside with rest | ⟨qs,rfl,rest⟩
    · obtain ⟨a,h⟩ := ih tail rest
      refine ⟨Function.update a r.1 false,?_⟩
      have skip : picked (Function.update a r.1 false) (r::rs) =
          picked (Function.update a r.1 false) rs := by simp [picked]
      rw [skip,unchanged,h]
    · obtain ⟨a,h⟩ := ih tail rest
      refine ⟨Function.update a r.1 true,?_⟩
      have keep : picked (Function.update a r.1 true) (r::rs) =
          r.2 :: picked (Function.update a r.1 true) rs := by simp [picked]
      rw [keep,unchanged,h]

private theorem signed_zero_iff {xs : List VertexWeight} (unique : (xs.map Prod.fst).Nodup) :
    (∃ a : Nat → Bool, signed a xs = 0) ↔ xs.map Prod.snd ∈ Partition := by
  rw [mem_Partition_iff_sublist]
  constructor
  · rintro ⟨a,zero⟩
    refine ⟨picked a xs,List.filter_sublist.map Prod.snd,?_⟩
    rw [signed_selection] at zero
    exact_mod_cast (sub_eq_zero.mp zero)
  · rintro ⟨ys,sub,eq⟩
    obtain ⟨a,found⟩ := select_sublist unique sub
    refine ⟨a,?_⟩
    rw [signed_selection,found]
    exact sub_eq_zero.mpr (by exact_mod_cast eq)

theorem feasible_weighted_iff_sublist {xs : List VertexWeight} (unique : (xs.map Prod.fst).Nodup)
    (target : Int) : Feasible (target,weightedRows xs) ↔
      ∃ ys : List Nat, ys.Sublist (xs.map Prod.snd) ∧
        (2*(ys.sum : ℚ) - ((xs.map Prod.snd).sum : ℚ))^2 ≤ (target : ℚ)+(diagonal xs : ℚ) := by
  constructor
  · rintro ⟨a,possible⟩
    refine ⟨picked a xs,List.filter_sublist.map Prod.snd,?_⟩
    rw [← signed_selection]
    change energyCost a (weightedRows xs) ≤ (target : ℚ) at possible
    linarith only [possible,weighted_square a xs]
  · rintro ⟨ys,sub,small⟩
    obtain ⟨a,pick⟩ := select_sublist unique sub
    refine ⟨a,?_⟩
    have square := weighted_square a xs
    rw [signed_selection,pick] at square
    change energyCost a (weightedRows xs) ≤ (target : ℚ)
    linarith only [small,square]

theorem weighted_cost_iff_sublist {xs : List VertexWeight} (unique : (xs.map Prod.fst).Nodup)
    (value : ℚ) : (∃ a : Nat → Bool, energyCost a (weightedRows xs) = value) ↔
      ∃ ys : List Nat, ys.Sublist (xs.map Prod.snd) ∧
        (2*(ys.sum : ℚ) - ((xs.map Prod.snd).sum : ℚ))^2 = value+(diagonal xs : ℚ) := by
  constructor
  · rintro ⟨a,read⟩
    refine ⟨picked a xs,List.filter_sublist.map Prod.snd,?_⟩
    rw [← signed_selection,← weighted_square,read]
  · rintro ⟨ys,sub,read⟩
    obtain ⟨a,found⟩ := select_sublist unique sub
    refine ⟨a,?_⟩
    have exactCost := weighted_square a xs
    rw [signed_selection,found,read] at exactCost
    linarith only [exactCost]

theorem partition_energy_iff (xs : List Nat) : Feasible (partitionEnergy xs) ↔ xs ∈ Partition := by
  let ws := indexed xs
  have pair : (∃ a, energyCost a (weightedRows ws) ≤ -((diagonal ws : Nat) : ℚ)) ↔
      ∃ a, signed a ws = 0 := by
    constructor
    · rintro ⟨a,le⟩
      have read := weighted_square a ws
      exact ⟨a,by nlinarith [sq_nonneg (signed a ws)]⟩
    · rintro ⟨a,zero⟩
      have read := weighted_square a ws
      rw [zero] at read
      exact ⟨a,by linarith⟩
  have names : (ws.map Prod.fst).Nodup := by
    simpa only [ws,indexed,List.map_map,Function.comp_def] using List.nodup_zipIdx_map_snd xs
  have weights : ws.map Prod.snd = xs := by
    simp only [ws,indexed,List.map_map,Function.comp_def,List.zipIdx_map_fst]
  have partition := signed_zero_iff names
  rw [weights] at partition
  change (∃ a, energyCost a (weightedRows ws) ≤ ((-(diagonal ws : Int)) : ℚ)) ↔ _
  simpa only [Int.cast_natCast] using pair.trans partition

#print axioms weighted_square
#print axioms partition_energy_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
