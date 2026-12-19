import ResidualLinearPacketSyndromeWedgeContraction
import ResidualTernaryAffineFanoTwoOmission

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction

open Cslib.Logic.PL Cslib.Complexity
open Contraction (Entry)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission (affine_xor_three)

set_option maxHeartbeats 1600000

def representatives (r : Row) : List Nat := [r.1.1,r.2.1.1,r.2.2.1]

def AffineProjection (r : Row) : Prop :=
  ∃ system : XORSAT.System, ∀ p : Potential, RowHolds r p ↔
    ∃ full : Potential, system.Holds full ∧ ∀ v ∈ representatives r, full v = p v

private theorem same_on_row (r : Row) {p q : Potential}
    (same : ∀ v ∈ representatives r, p v = q v) : RowHolds r p ↔ RowHolds r q := by
  have x := same r.1.1 (by simp [representatives])
  have y := same r.2.1.1 (by simp [representatives])
  have z := same r.2.2.1 (by simp [representatives])
  simp only [RowHolds,colour,x,y,z]

theorem distinct_not_affine {x y z : Entry} (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1)
    (yz : y.1 ≠ z.1) : ¬ AffineProjection (x,y,z) := by
  rintro ⟨system,models⟩
  let paint (b c : Bool) : Potential := fun v =>
    if v = x.1 then x.2 else if v = y.1 then b ^^ y.2 else if v = z.1 then c ^^ z.2 else false
  have valueX (b c : Bool) : paint b c x.1 = x.2 := by simp [paint]
  have valueY (b c : Bool) : paint b c y.1 = (b ^^ y.2) := by simp [paint,Ne.symm xy]
  have valueZ (b c : Bool) : paint b c z.1 = (c ^^ z.2) := by simp [paint,Ne.symm xz,Ne.symm yz]
  have cancel (b c : Bool) : ((b ^^ c) ^^ c) = b := by cases b <;> cases c <;> rfl
  have reading (b c : Bool) : RowHolds (x,y,z) (paint b c) ↔ b = true ∨ c = true := by
    simp only [RowHolds,colour,valueX,valueY,valueZ,cancel,Bool.xor_self,Bool.false_xor]
  obtain ⟨p,hp,readP⟩ := (models _).mp ((reading true false).mpr (Or.inl rfl))
  obtain ⟨q,hq,readQ⟩ := (models _).mp ((reading false true).mpr (Or.inr rfl))
  obtain ⟨s,hs,readS⟩ := (models _).mp ((reading true true).mpr (Or.inl rfl))
  let combined : Potential := fun v => p v + q v + s v
  have fit : system.Holds combined := by
    intro e used
    exact affine_xor_three (fun _ _ => rfl) (hp e used) (hq e used) (hs e used)
  have triple (b : Bool) : b + b + b = b := by cases b <;> rfl
  have first (b : Bool) : (true ^^ b) + (false ^^ b) + (true ^^ b) = (false ^^ b) := by
    cases b <;> rfl
  have second (b : Bool) : (false ^^ b) + (true ^^ b) + (true ^^ b) = (false ^^ b) := by
    cases b <;> rfl
  have returns (v : Nat) (hv : v ∈ representatives (x,y,z)) : combined v = paint false false v := by
    dsimp only [combined]
    rw [readP v hv,readQ v hv,readS v hv]
    simp only [representatives,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · simp only [valueX,triple]
    · simp only [valueY,first]
    · simp only [valueZ,second]
  have invalid := (reading false false).mp ((models _).mpr ⟨combined,fit,returns⟩)
  simp at invalid

theorem affine_projection_iff_collision (r : Row) :
    AffineProjection r ↔ collision r = true := by
  constructor
  · intro represents
    by_contra openRow
    rcases r with ⟨x,y,z⟩
    have distinct : ¬x.1 = y.1 ∧ ¬x.1 = z.1 ∧ ¬y.1 = z.1 := by
      simpa [collision,Bool.or_eq_true,not_or,and_assoc] using openRow
    exact distinct_not_affine distinct.1 distinct.2.1 distinct.2.2 represents
  · intro hasCollision
    have collapses : (collapse r).isSome = true := (collapse_detects r).trans hasCollision
    obtain ⟨ps,hit⟩ := Option.isSome_iff_exists.mp collapses
    refine ⟨equations ps,?_⟩
    intro p
    have here (a : Potential) : (equations ps).Holds a ↔ RowHolds r a := by
      exact (Contraction.pins_hold ps a).trans (collapse_exact hit a)
    exact ⟨fun yes => ⟨p,(here p).mpr yes,fun _ _ => rfl⟩,fun ⟨a,ha,same⟩ =>
      (same_on_row r same).mp ((here a).mp ha)⟩

private theorem linked_empty {x y : Nat} (path : Linked [] x y) : x = y := by
  induction path with
  | rel _ _ used => exact (List.not_mem_nil used).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ one two => exact one.trans two

theorem no_pins_lookup {ns : List Nat} {v : Nat} (used : v ∈ ns) :
    Contraction.lookup (Contraction.table ns []) v = (v,false) := by
  have root : Contraction.rep ns (Contraction.graph []) v = v :=
    (linked_empty (Contraction.rep_linked ns [] v)).symm
  have fit : (Contraction.equations []).Holds (fun _ => false) := by
    simp [Contraction.equations,AffineSystem.Holds]
  have bias : Contraction.bias [] v v = false :=
    Contraction.bias_exact fit (Relation.EqvGen.refl v)
  simp only [Contraction.table_read used,Contraction.data,root,bias]

theorem distinct_unpinned_open {ws : List Wedge} (nonempty : ws ≠ [])
    (distinct : ∀ w ∈ ws, w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2) :
    attempt ([],ws) = none := by
  let qs := signatures ([],ws)
  have each (r : Row) (hr : r ∈ qs) : collapse r = none := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    have inNames {v : Nat} (used : v ∈ wedgeNames w) : v ∈ names ([],ws) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,used⟩)
    obtain ⟨xy,xz,yz⟩ := distinct w hw
    have ra := no_pins_lookup (inNames (v := w.1) (by simp [wedgeNames]))
    have rb := no_pins_lookup (inNames (v := w.2.1) (by simp [wedgeNames]))
    have rc := no_pins_lookup (inNames (v := w.2.2) (by simp [wedgeNames]))
    simp [signature,ra,rb,rc,collapse,xy,xz,yz]
  have board : forced qs = [] :=
    List.flatMap_eq_nil_iff.mpr (fun r hr => by simp [each r hr])
  have openAll : openRows qs = qs := List.filter_eq_self.mpr (fun r hr => by simp [each r hr])
  have remain : qs ≠ [] := by simpa [qs,signatures] using nonempty
  have ok : check [] = true := by decide +kernel
  have result : finish qs = none := by simp [finish,board,openAll,remain,ok]
  simpa [attempt,qs,ok] using result

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction
