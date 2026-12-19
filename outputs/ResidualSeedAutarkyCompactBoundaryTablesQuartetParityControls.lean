import ResidualSeedAutarkyCompactBoundaryTablesQuartetParitySolve
import ResidualSeedAutarkyCompactBoundaryTablesParityChainControls
import ResidualNAEClosureFixtures

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open Tables.ParityChain.Controls (dense)

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

theorem shared_three {common : Names} {x y : Nat} {b c : Bool} {a : Nat → Bool}
    (left : (equation (common ++ [x]) b).Holds a)
    (right : (equation (common ++ [y]) c).Holds a) :
    (a x ^^ a y) = (b ^^ c) := by
  have cancel (p u v : Bool) : ((p ^^ u) ^^ (p ^^ v)) = (u ^^ v) := by
    cases p <;> cases u <;> cases v <;> decide
  simp only [equation,AffineEquation.Holds,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor] at left right
  rw [← cancel (common.map a).sum (a x) (a y),left,right]

def nae (xs : Names) : CNF Nat := [xs.map (·,true),xs.map (·,false)]

def completeFive : CNF Nat :=
  (List.range 5).flatMap fun x => (List.range 5).flatMap fun y =>
    ((List.range 5).filter fun z => decide (x < y ∧ y < z)).flatMap fun z => nae [x,y,z]

def corrections (s : AffineAbsorption.State) : CNF Nat :=
  let ts := Closure.pack s.2
  let combined := s.1 ++ learn s.2 ++ CoverEliminate.AffineFrame.frame ts
  CoverEliminate.Clauses.decode (CoverEliminate.AffineFrame.withTape
    (CoverEliminate.AffineFrame.prepareFrame combined) ts)

theorem fano_has_no_quartet : scopes CanonicalResidual.NAE.fano = [] := by
  decide +kernel

private theorem union_size (u v : Names) :
    (union u v).length = (u.toFinset ∪ v.toFinset).card := by
  unfold union
  rw [List.length_insertionSort,← List.toFinset_card_of_nodup (List.nodup_dedup _),
    List.toFinset_dedup,List.toFinset_append]

theorem linear_scopes_empty {f : CNF Nat}
    (three : ∀ r ∈ f,(labels r).length = 3)
    (linear : ∀ r ∈ f,∀ q ∈ f,(labels r).toFinset ≠ (labels q).toFinset →
      ((labels r).toFinset ∩ (labels q).toFinset).card ≤ 1) :
    scopes f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s used
  have four := scopes_width used
  have p := (List.mem_filter.mp (List.mem_dedup.mp used)).1
  obtain ⟨u,hu,taken⟩ := List.mem_flatMap.mp p
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp taken
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hu)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hv)
  rw [union_size] at four
  have left : (labels r).toFinset.card = 3 :=
    (List.toFinset_card_of_nodup (List.nodup_dedup _)).trans (three r hr)
  have right : (labels q).toFinset.card = 3 :=
    (List.toFinset_card_of_nodup (List.nodup_dedup _)).trans (three q hq)
  by_cases same : (labels r).toFinset = (labels q).toFinset
  · simp [← same,left] at four
  · have overlap := linear r hr q hq same
    have count := Finset.card_union_add_card_inter (labels r).toFinset (labels q).toFinset
    omega

theorem linear_declines {f : CNF Nat}
    (three : ∀ r ∈ f,(labels r).length = 3)
    (linear : ∀ r ∈ f,∀ q ∈ f,(labels r).toFinset ≠ (labels q).toFinset →
      ((labels r).toFinset ∩ (labels q).toFinset).card ≤ 1) :
    sat f = none := by
  unfold sat solve learn
  simp only [linear_scopes_empty three linear,List.flatMap_nil,List.isEmpty_nil,ite_true,ite_self]

#print axioms shared_three
#print axioms linear_scopes_empty
#print axioms linear_declines
#print axioms fano_has_no_quartet

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls
