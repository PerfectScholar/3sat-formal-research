import ModThreeCoordinateRawLift
import ModThreeMixedExclusiveRows
import Mathlib.Data.List.Sort

/-! Encode named positive supports as affine coordinate readings. -/
namespace CanonicalResidual.ModThreeDense.CoordinateMasks.RawPacking

open Cslib.Logic.PL
open RawLift (pad)
open MixedMasks.Relative.ExclusiveChoice (Scope ports)
open CanonicalResidual.ModThreeDense.MixedMasks.Relative
open CoordinateMasks (active)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences (basis)

set_option maxHeartbeats 3650000
set_option maxRecDepth 18000

def pack (n : Nat) (xs : Scope) (rhs : F) : Row :=
  ⟨(List.range n).map (fun i => if xs.contains i then 1 else 0),rhs⟩

theorem pack_width (n : Nat) (xs : Scope) (rhs : F) : (pack n xs rhs).coeffs.length = n := by simp [pack]

theorem basis_pack (n i : Nat) : basis n i = pack n [i] 0 := by
  simp [basis,pack]

private theorem word_at {n : Nat} (xs : Scope) (rhs : F) {i : Nat} (inside : i < n) :
    (pack n xs rhs).coeffs[i]? = some (if xs.contains i then 1 else 0) := by
  have insideRange : i < (List.range n).length := by simpa using inside
  simp [pack,List.getElem?_eq_getElem insideRange]

theorem active_mem_pack {m n : Nat} {xs : Scope} {rhs : F} {p : F × Nat} :
    p ∈ active (pad m (pack n xs rhs)).coeffs 0 ↔
      p.1 = 1 ∧ ∃ i ∈ xs,i < n ∧ p.2 = m+i := by
  rw [active,List.mem_filter,List.mem_zipIdx_iff_getElem?]
  change ((List.replicate m (0 : F) ++ (pack n xs rhs).coeffs)[p.2]? = some p.1 ∧ (p.1 != 0) = true) ↔ _
  constructor
  · rintro ⟨got,nonzero⟩
    have off : p.1 ≠ 0 := bne_iff_ne.mp nonzero
    by_cases early : p.2 < m
    · rw [List.getElem?_append_left (by simpa using early),List.getElem?_replicate_of_lt early] at got
      exact (off (Option.some.inj got).symm).elim
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt early),List.length_replicate] at got
      have width : p.2-m < n := by
        simpa only [pack_width] using (List.getElem?_eq_some_iff.mp got).1
      have name : p.2 = m+(p.2-m) := by omega
      rw [word_at xs rhs width] at got
      by_cases member : p.2-m ∈ xs
      · have one : p.1 = 1 := by simpa only [List.contains_iff_mem.mpr member,ite_true] using (Option.some.inj got).symm
        exact ⟨one,_,member,width,name⟩
      · have absent : xs.contains (p.2-m) = false := Bool.eq_false_iff.mpr
          (fun yes => member (List.contains_iff_mem.mp yes))
        have eq : p.1 = 0 := by simpa only [absent,Bool.false_eq_true,ite_false] using (Option.some.inj got).symm
        exact (off eq).elim
  · rintro ⟨one,i,used,inside,index⟩
    refine ⟨?_,?_⟩
    · rw [index,List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
        word_at xs rhs inside,List.contains_iff_mem.mpr used,one]
      rfl
    · rw [one]
      decide

theorem ports_pack {m n : Nat} {xs : Scope} {rhs : F}
    (sorted : xs.Pairwise (· < ·)) (bound : ∀ i ∈ xs,i < n) :
    ports (pad m (pack n xs rhs)) = xs.map (m+·) := by
  let z := (pad m (pack n xs rhs)).coeffs
  have sortedAll : (z.zipIdx).Pairwise (fun p q => p.2 < q.2) := by
    rw [← List.pairwise_map,List.zipIdx_map_snd,← List.range_eq_range']
    exact List.pairwise_lt_range
  have sortedPorts : (ports (pad m (pack n xs rhs))).Pairwise (· < ·) := by
    change ((z.zipIdx.filter (fun p : F × Nat => p.1 != 0)).map Prod.snd).Pairwise (· < ·)
    exact List.pairwise_map.mpr (sortedAll.filter (fun p : F × Nat => p.1 != 0))
  have increase : (xs.map (m+·)).Pairwise (· < ·) :=
    sorted.map _ (fun _ _ le => Nat.add_lt_add_left le m)
  refine List.Pairwise.eq_of_mem_iff sortedPorts increase (fun i => ?_)
  constructor
  · intro listed
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp listed
    obtain ⟨_,j,hj,_,index⟩ := active_mem_pack.mp used
    exact List.mem_map.mpr ⟨j,hj,index.symm⟩
  · intro listed
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp listed
    have member : ((1 : F),m+j) ∈ active (pad m (pack n xs rhs)).coeffs 0 :=
      active_mem_pack.mpr ⟨rfl,j,hj,bound j hj,rfl⟩
    exact List.mem_map_of_mem (f := Prod.snd) member

theorem active_pack {m n : Nat} {xs : Scope} {rhs : F}
    (sorted : xs.Pairwise (· < ·)) (bound : ∀ i ∈ xs,i < n) :
    active (pad m (pack n xs rhs)).coeffs 0 = xs.map (fun i => (1,m+i)) := by
  let fix := fun i : Nat => ((1 : F),i)
  have same := congrArg (List.map fix) (ports_pack (m := m) (rhs := rhs) sorted bound)
  change (active (pad m (pack n xs rhs)).coeffs 0 |>.map Prod.snd).map fix = _ at same
  simp only [List.map_map,Function.comp_def,fix] at same
  rw [← same]
  refine (List.map_id _).symm.trans (List.map_congr_left fun p hp => ?_)
  exact (Prod.ext (active_mem_pack.mp hp).1 rfl)

theorem unit_row {m n v : Nat} (fit : v < n) :
    PairMasks.available (pad m (basis n v)) = true ∧
      PairMasks.rowsFor (pad m (basis n v)) = [] := by
  rw [basis_pack]
  have support : active (pad m (pack n [v] 0)).coeffs 0 = [(1,m+v)] :=
    active_pack (by simp) (by simp [fit])
  have allowed : (PairMasks.bits.filter (fun d => (1 : F) * PairMasks.bit d - 0 == 2)) = [] := by decide +kernel
  constructor
  · simp [PairMasks.available,support]
  · rw [PairMasks.rowsFor,support]
    change (List.map (fun d : Bool => [(m+v,!d)])
      (PairMasks.bits.filter (fun d => (1 : F) * PairMasks.bit d - 0 == 2))) = _
    rw [allowed]
    rfl

theorem pair_row {m n u v : Nat} (order : u < v) (fit : v < n) :
    PairMasks.available (pad m (pack n [u,v] 0)) = true ∧
      PairMasks.rowsFor (pad m (pack n [u,v] 0)) = [[(m+u,false),(m+v,false)]] := by
  have support : active (pad m (pack n [u,v] 0)).coeffs 0 = [(1,m+u),(1,m+v)] :=
    active_pack (by simp [order]) (by intro i h; rcases List.mem_pair.mp h with rfl | rfl <;> omega)
  have forbidden : (PairMasks.pairs.filter (fun d =>
      (1 : F) * PairMasks.bit d.1 + (1 : F) * PairMasks.bit d.2 - 0 == 2)) = [(true,true)] := by decide +kernel
  constructor
  · simp [PairMasks.available,support]
  · rw [PairMasks.rowsFor,support]
    change (List.map (fun d : Bool × Bool => [(m+u,!d.1),(m+v,!d.2)])
      (PairMasks.pairs.filter (fun d => (1 : F) * PairMasks.bit d.1 + 1 * PairMasks.bit d.2 - 0 == 2))) = _
    rw [forbidden]
    rfl

theorem demand_row {m n : Nat} {xs : Scope} (len : xs.length = 3)
    (sorted : xs.Pairwise (· < ·)) (bound : ∀ i ∈ xs,i < n) :
    PairMasks.available (pad m (pack n xs 1)) = false ∧
    PairMasks.rowsFor (pad m (pack n xs 1)) = [] ∧
    ExclusiveRows.compileRow (pad m (pack n xs 1)) = [ExclusiveRows.positive (xs.map (m+·))] := by
  have support := active_pack (m := m) (rhs := 1) sorted bound
  have zero : ExclusiveRows.permits (pad m (pack n xs 1)) 0 = false := by
    change ((0 : F) - 1 != 2) = false
    decide
  have one : ExclusiveRows.permits (pad m (pack n xs 1)) 1 = true := by
    change ((1 : F) - 1 != 2) = true
    decide
  refine ⟨by simp [PairMasks.available,support,len],?_,?_⟩
  · unfold PairMasks.rowsFor
    rw [support]
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_⟩⟩⟩ <;> simp_all
  · unfold ExclusiveRows.compileRow
    simp only [zero,Bool.false_eq_true,ite_false,support,List.filter_map,Function.comp_def,one,
      List.filter_true,ExclusiveRows.positive,List.map_map]

end CanonicalResidual.ModThreeDense.CoordinateMasks.RawPacking
