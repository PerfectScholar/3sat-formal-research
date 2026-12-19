import ResidualCompanionSquarePaddingExact
import ResidualAffineEmptyThreeOuterProjectionPadding

namespace CanonicalResidual.CompanionSquare

open Cslib.Logic.PL
open CNF (PHPExtVar pigeonholeExt mem_pigeonholeExt phpStartClause phpStopClause phpStepClause phpExtHoleClause)
open AffineEmptyThreeEncoding.Padding (family fill pigeonhole_shape)
open AffineEmptyThreeEncoding.OuterProjection (sourceName sourceName_inj pigeonhole_outer_recovery)
open ChainMatching.Layout (Arranged)
open FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)

set_option maxHeartbeats 900000
set_option maxRecDepth 19000

private abbrev Lit := Literal Nat

private theorem pigeonhole_wide {m n : Nat} {r : Clause Nat}
    (hr : r ∈ pigeonhole m n) (size : r.length = 3) :
    ∃ i : Fin m, ∃ j : Fin n, r = (phpStepClause i j).relabel Encodable.encode := by
  obtain ⟨s,seen,rfl⟩ := List.mem_map.mp hr
  rcases mem_pigeonholeExt.mp seen with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,k,j,_,rfl⟩
  · simp [Clause.relabel,phpStartClause] at size
  · simp [Clause.relabel,phpStopClause] at size
  · exact ⟨i,j,rfl⟩
  · simp [Clause.relabel,phpExtHoleClause] at size

theorem pigeonhole_unique_wide (m n : Nat) : UniqueWideSupport (pigeonhole m n) := by
  intro r hr s hs sizeR sizeS same
  obtain ⟨i,j,rfl⟩ := pigeonhole_wide hr sizeR
  obtain ⟨k,t,rfl⟩ := pigeonhole_wide hs sizeS
  have hole : Encodable.encode (Sum.inl (i,j) : PHPExtVar m n) ∈
      support ((phpStepClause i j).relabel Encodable.encode) := by
    simp [support,Clause.relabel,Prod.map,phpStepClause]
  rw [same] at hole
  simp [support,Clause.relabel,Prod.map,phpStepClause,Encodable.encode_injective.eq_iff] at hole
  have equal : i = k ∧ j = t := by
    rcases hole with impossible | equal | impossible
    · omega
    · exact equal
    · omega
  rcases equal with ⟨rfl,rfl⟩
  rfl

theorem pigeonhole_read_unit {m n : Nat} {l : Lit}
    (used : [l] ∈ pigeonhole m n) :
    (∃ i : Fin m, l = (Encodable.encode (Sum.inr (i,0) : PHPExtVar m n),true)) ∨
      (∃ i : Fin m, l = (Encodable.encode (Sum.inr (i,Fin.last n) : PHPExtVar m n),false)) := by
  obtain ⟨s,seen,eq⟩ := List.mem_map.mp used
  rcases mem_pigeonholeExt.mp seen with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,k,j,_,rfl⟩
  · exact .inl ⟨i,(List.cons.inj eq).1.symm⟩
  · exact .inr ⟨i,(List.cons.inj eq).1.symm⟩
  · simp [Clause.relabel,phpStepClause] at eq
  · simp [Clause.relabel,phpExtHoleClause] at eq

/-- A source unit has its satisfying sign only at the end of the chain where
that sign is absent from every step. Hole clauses use a disjoint kind of name. -/
theorem pigeonhole_no_unit_in_wide {m n : Nat} {l : Lit} {r : Clause Nat}
    (unit : [l] ∈ pigeonhole m n) (used : r ∈ pigeonhole m n) (wide : 1 < r.length) :
    l ∉ r := by
  obtain ⟨s,ss,rfl⟩ := List.mem_map.mp used
  rcases mem_pigeonholeExt.mp ss with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,j,rfl⟩ | ⟨k,t,j,_,rfl⟩
  · simp [Clause.relabel,phpStartClause] at wide
  · simp [Clause.relabel,phpStopClause] at wide
  · have notFirst : (0 : Fin (n + 1)) ≠ j.succ := by
      intro eq
      have val := congrArg Fin.val eq
      simp at val
    have notLast : Fin.last n ≠ j.castSucc := by
      intro eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_last,Fin.val_castSucc] at val
      have lt := j.isLt
      omega
    rcases pigeonhole_read_unit unit with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp [Clause.relabel,Prod.map,phpStepClause,Encodable.encode_injective.eq_iff,notFirst]
      omega
    · simp [Clause.relabel,Prod.map,phpStepClause,Encodable.encode_injective.eq_iff,notLast]
  · rcases pigeonhole_read_unit unit with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp [Clause.relabel,Prod.map,phpExtHoleClause]
    · simp [Clause.relabel,Prod.map,phpExtHoleClause]
      omega

/-- The actual square pass on every shuffled double encoding has exactly the
original source units and the untouched packets of nonunit source clauses. -/
theorem pigeonhole_contract_rows_exact (u : Nat ↪ Nat) (m n : Nat) {g : CNF Nat}
    (view : Arranged g ((family m n).relabel u)) {r : Clause Nat} :
    let inner := OrientedLinkBatch.reduce (CompanionCollapse.collapse g)
    let label : Nat ↪ Nat := ⟨sourceName u,sourceName_inj u⟩
    r ∈ contract inner ↔
      (∃ l : Lit, [l] ∈ pigeonhole m n ∧ r = [liftedLiteral label l]) ∨
      (r ∈ inner ∧ ∃ p ∈ (pigeonhole m n).zipIdx, ∃ s ∈ fill p,
        r.Perm (s.relabel label) ∧ 1 < p.1.length) := by
  dsimp only
  rw [contract_rows_exact ⟨sourceName u,sourceName_inj u⟩
    (pigeonhole_shape m n) (pigeonhole_unique_wide m n) (pigeonhole_outer_recovery u m n view)]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨old,p,hp,s,hs,perm,none⟩
    have listed := List.fst_mem_of_mem_zipIdx hp
    have nonempty := (pigeonhole_shape m n p.1 listed).1
    refine ⟨old,p,hp,s,hs,perm,?_⟩
    rcases p with ⟨q,i⟩
    cases q with
    | nil => exact (nonempty rfl).elim
    | cons l rs =>
      cases rs with
      | nil => exact (none l listed (List.mem_cons_self ..)).elim
      | cons k rs => simp
  · rintro ⟨old,p,hp,s,hs,perm,wide⟩
    exact ⟨old,p,hp,s,hs,perm,fun _ used =>
      pigeonhole_no_unit_in_wide used (List.fst_mem_of_mem_zipIdx hp) wide⟩

end CanonicalResidual.CompanionSquare
