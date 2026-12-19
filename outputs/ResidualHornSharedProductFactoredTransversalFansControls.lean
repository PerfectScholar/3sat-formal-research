import ResidualHornSharedProductFactoredTransversalFansScan

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseLearning (pin)

set_option maxRecDepth 19000
set_option maxHeartbeats 3500000

private def oneRow : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def star : Graph := [(0,1),(0,2),(0,3),(0,4),(0,5)]

private def partialStar : Graph := [(0,1),(0,2),(0,3),(0,4)]

private def completeBipartite : Graph :=
  [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]

theorem transversal_control_exposes_fan :
    source (encode oneRow) = query oneRow star ∧
    centres (oneRow,star) = [0] ∧ (compile (oneRow,star)).2 = [] ∧
    XORSAT.Satisfiable (compile (oneRow,star)).1 := by
  let a : Cofactor.Assignment := fun v => v == 1 || v == 4
  exact ⟨rfl,rfl,rfl,⟨a,(AffineRows.test_exact ..).mp rfl⟩⟩

theorem two_neighbours_do_not_cover :
    centres (oneRow,partialStar) = [] ∧
    AffineCoverGrouped.Saturation.Stopped (query oneRow partialStar) ∧
    compile (oneRow,partialStar) = query oneRow partialStar := by
  have shape : Shaped oneRow partialStar := by
    rintro ⟨u,v⟩ used
    simp only [partialStar,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
    rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have empty : centres (oneRow,partialStar) = [] := rfl
  have same : compile (oneRow,partialStar) = query oneRow partialStar := rfl
  have none : AffineCoverGrouped.Saturation.offer (query oneRow partialStar) = none :=
    (centres_empty_iff (p := (oneRow,partialStar)) shape).mp empty
  exact ⟨empty,⟨query_pair_stopped shape,none⟩,same⟩

theorem mutual_fans_refute_before_products :
    centres (oneRow,completeBipartite) = [0,1,2,3,4,5] ∧
    (compile (oneRow,completeBipartite)).2 = [] ∧
    ¬ XORSAT.Satisfiable (compile (oneRow,completeBipartite)).1 := by
  have found : centres (oneRow,completeBipartite) = [0,1,2,3,4,5] := rfl
  have empty : (compile (oneRow,completeBipartite)).2 = [] := rfl
  refine ⟨found,empty,?_⟩
  rintro ⟨a,on⟩
  let added := [pin (0,false),pin (1,false),pin (2,false),pin (3,false),pin (4,false),pin (5,false)]
  have joined : (compile (oneRow,completeBipartite)).1 = board oneRow ++ added := rfl
  rw [joined] at on
  obtain ⟨base,units⟩ := (AffineRelativeBasis.holds_append (board oneRow) added a).mp on
  have fixed (x : Nat) (hit : pin (x,false) ∈ added) : a x = false :=
    (AffineClauseVolume.pin_holds a (x,false)).mp (units (pin (x,false)) hit)
  have first : row 0 ∈ board oneRow := List.mem_map_of_mem (List.mem_range.mpr (by decide))
  have parity := (row_exact 0 a).mp (base (row 0) first)
  change (a 0 ^^ (a 1 ^^ a 2)) = true at parity
  rw [fixed 0 (by decide),fixed 1 (by decide),fixed 2 (by decide)] at parity
  exact Bool.false_ne_true parity

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans
