import ResidualAffineEmptyThreeOuterProjection
import ResidualAffineEmptyThreePaddingPigeonhole
import ResidualCompanionSquarePadding

namespace CanonicalResidual.AffineEmptyThreeEncoding.OuterProjection

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged)
open Padding (Shape fork fill padded family)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)

set_option maxHeartbeats 900000
set_option maxRecDepth 19000

private theorem sibling_of_fork {v : Nat} {x y : Literal Nat} {s : Clause Nat}
    (used : s ∈ fork v [x,y]) :
    ∃ r ∈ fork v [x,y], r ≠ s ∧ s.getD 2 (0,false) ∈ r := by
  simp only [fork,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨[(v,false),x,y],by simp [fork],by simp,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))⟩
  · exact ⟨[(v,true),x,y],by simp [fork],by simp,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))⟩

/-- Short source clauses supply their negative third literals in pairs because
padding takes both signs of a fresh variable. Already ternary rows are handled
by the separate hypothesis on their third sign. -/
theorem padded_repeated {f : CNF Nat} (shape : Shape f)
    (ternaryPositive : ∀ r ∈ f, r.length = 3 → (r.getD 2 (0,false)).2 = true) :
    RepeatedNegativeThird (padded f) := by
  intro p hp negative
  obtain ⟨packet,packetUsed,generated⟩ := List.mem_flatMap.mp (List.fst_mem_of_mem_zipIdx hp)
  have source := List.fst_mem_of_mem_zipIdx packetUsed
  obtain ⟨nonempty,small,_⟩ := shape _ source
  obtain ⟨r,i⟩ := packet
  have sibling : ∃ s ∈ fill (r,i), s ≠ p.1 ∧ p.1.getD 2 (0,false) ∈ s := by
    match r, nonempty, small with
    | [], nonempty, _ => exact (nonempty rfl).elim
    | [a], _, _ =>
      rcases List.mem_append.mp generated with first | second
      · obtain ⟨s,hs,hne,hthird⟩ := sibling_of_fork first
        exact ⟨s,List.mem_append_left _ hs,hne,hthird⟩
      · obtain ⟨s,hs,hne,hthird⟩ := sibling_of_fork second
        exact ⟨s,List.mem_append_right _ hs,hne,hthird⟩
    | [a,b], _, _ => exact sibling_of_fork generated
    | [a,b,c], _, _ =>
      have eq : p.1 = [visible a,visible b,visible c] := List.mem_singleton.mp generated
      have pos : c.2 = true := ternaryPositive _ source rfl
      have neg : c.2 = false := by rw [eq] at negative; exact negative
      rw [pos] at neg
      contradiction
    | a::b::c::d::rest, _, room =>
      change (a::b::c::d::rest).length ≤ 3 at room
      simp only [List.length_cons] at room
      omega
  obtain ⟨s,hs,apart,seen⟩ := sibling
  have paddedMember : s ∈ padded f := List.mem_flatMap.mpr ⟨(r,i),packetUsed,hs⟩
  obtain ⟨j,gets⟩ := List.mem_iff_getElem?.mp paddedMember
  have indexed : (s,j) ∈ (padded f).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr gets
  refine ⟨(s,j),indexed,fun eq => apart ?_,seen⟩
  exact congrArg Prod.fst (OuterCompanions.same_entry indexed hp eq)

private theorem pigeonhole_ternary_positive (m n : Nat) :
    ∀ r ∈ pigeonhole m n, r.length = 3 → (r.getD 2 (0,false)).2 = true := by
  intro r member size
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp member
  rcases CNF.mem_pigeonholeExt.mp hs with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,k,j,_,rfl⟩
  · simp [Clause.relabel,CNF.phpStartClause] at size
  · simp [Clause.relabel,CNF.phpStopClause] at size
  · rfl
  · simp [Clause.relabel,CNF.phpExtHoleClause] at size

theorem pigeonhole_repeated (m n : Nat) : RepeatedNegativeThird (padded (pigeonhole m n)) :=
  padded_repeated (Padding.pigeonhole_shape m n) (pigeonhole_ternary_positive m n)

/-- The actual two existing passes reconstruct the inner padded pigeonhole
formula on every rearrangement, without reading variable tags or packet indices. -/
theorem pigeonhole_outer_recovery (u : Nat ↪ Nat) (m n : Nat) {g : CNF Nat}
    (view : Arranged g ((family m n).relabel u)) :
    Arranged (OrientedLinkBatch.reduce (CompanionCollapse.collapse g))
      ((padded (pigeonhole m n)).relabel (sourceName u)) :=
  reduce_arranged u (Padding.padded_shape (Padding.pigeonhole_shape m n)) view (pigeonhole_repeated m n)

theorem pigeonhole_recovers_units (u : Nat ↪ Nat) (m n : Nat) {g : CNF Nat}
    (view : Arranged g ((family m n).relabel u)) {l : Literal Nat}
    (used : [l] ∈ pigeonhole m n) :
    [Prod.map (sourceName u) id (visible l)] ∈
      CompanionSquare.contract (OrientedLinkBatch.reduce (CompanionCollapse.collapse g)) :=
  CompanionSquare.padded_unit_recovery ⟨sourceName u,sourceName_inj u⟩
    (pigeonhole_outer_recovery u m n view) used

end CanonicalResidual.AffineEmptyThreeEncoding.OuterProjection
