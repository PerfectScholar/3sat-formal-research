import ResidualAffineDenialOrbitConditionalBankMatrix
import ResidualAffineDenialOrbitKeyCover

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open AffineClauseVolume (Bits Covered worlds extend mem_worlds restrict_world)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 19000
set_option maxHeartbeats 4600000

abbrev Fiber := (Equations × Equations) × Word

def conditioned (p : Fiber) : Equations := TwoKernels.leftRegion p.1.1 p.1.2 p.2

def restrictWith (u : Table) (tags : List Word × List Word) : Table :=
  (u.1,((u.2.zip tags.2).filter fun iw => tags.1.headD [] == iw.2).map Prod.fst)

def restrict (p : Fiber) (u : Table) : Table :=
  restrictWith u (TwoKernels.marked (p.1.1,((p.1.2,[p.2]),u)))

def bill (p : Fiber × List Table) : OrderedOverlap.Matrix :=
  OrderedOverlap.matrix (conditioned p.1) (p.2.map (restrict p.1))

def certified (p : Fiber × List Table) : Bool := OrderedOverlap.covers (bill p)

theorem word_filter (p : Fiber) (u : Table) :
    (restrict p u).2 = u.2.filter (fun w =>
      TwoKernels.leftMark p.1.1 p.1.2 u.1 (TwoKernels.free p.1.1 p.1.2 u.1) p.2 ==
      TwoKernels.rightMark p.1.1 p.1.2 u.1 (TwoKernels.free p.1.1 p.1.2 u.1) w) := by
  unfold restrict restrictWith TwoKernels.marked
  dsimp only []
  rw [KeyCover.filter_zip_map]
  rfl

theorem mem_restrict {p : Fiber} {u : Table} {w : Word}
    (size : p.2.length = p.1.2.length) (live : XORSAT.Satisfiable (conditioned p))
    (wide : ∀ v ∈ u.2,v.length = u.1.length) :
    w ∈ (restrict p u).2 ↔ w ∈ u.2 ∧ XORSAT.Satisfiable (TwoKernels.leftRegion (conditioned p) u.1 w) := by
  rw [word_filter,List.mem_filter]
  apply and_congr_right
  intro used
  rw [beq_iff_eq]
  exact (TwoKernels.compatible_iff_marks size (wide w used) live).symm

theorem restricted_event {p : Fiber} {u : Table} {a : Assignment}
    (fit : (conditioned p).Holds a)
    (size : p.2.length = p.1.2.length)
    (wide : ∀ w ∈ u.2,w.length = u.1.length) :
    signature u.1 a ∈ (restrict p u).2 ↔ signature u.1 a ∈ u.2 := by
  rw [mem_restrict size ⟨a,fit⟩ wide]
  refine ⟨And.left,fun present => ⟨present,?_⟩⟩
  exact ⟨a,(holds_append ..).mpr ⟨fit,(TwoKernels.pinned_exact (wide _ present) _).mpr rfl⟩⟩

theorem certified_properties {p : Fiber} {ts : List Table}
    (size : p.2.length = p.1.2.length) (live : XORSAT.Satisfiable (conditioned p))
    (shape : ∀ t ∈ ts, t.2.Nodup ∧ ∀ w ∈ t.2,w.length = t.1.length) :
    (certified (p,ts) = true →
      ∀ a : Assignment, (conditioned p).Holds a → ∃ t ∈ ts,signature t.1 a ∈ t.2) ∧
    (∀ (j i : Nat) (hj : j < ts.length) (hi : i < j),
      (∀ a : Assignment, (conditioned p).Holds a →
        signature ts[j].1 a ∈ ts[j].2 ∨ signature ts[i].1 a ∈ ts[i].2) →
      certified (p,ts) = true) := by
  classical
  let base := conditioned p
  let tabs := ts.map (restrict p)
  let all := base ++ tabs.flatMap Prod.fst
  let s := (XORSAT.labels all).toFinset
  let mat := bill (p,ts)
  let event := OrderedOverlap.tableEvent s base tabs
  have scope : Covered s all := fun e he v hv =>
    List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  have baseScope : Covered s base := fun e he => scope e (List.mem_append_left _ he)
  have charts (t : Table) (ht : t ∈ tabs) : Covered s t.1 := fun e he =>
    scope e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,he⟩))
  have good (t : Table) (ht : t ∈ tabs) : t.2.Nodup ∧
      ∀ w ∈ t.2,w.length = t.1.length ∧ XORSAT.Satisfiable (TwoKernels.leftRegion base t.1 w) := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have h := shape u hu
    refine ⟨?_,fun w hw => ?_⟩
    · rw [word_filter]
      exact h.1.filter _
    · obtain ⟨uses,has⟩ := (mem_restrict size live h.2).mp hw
      exact ⟨h.2 w uses,has⟩
  have measures := OrderedOverlap.table_measures live baseScope charts good
  have idx : mat.2.1.length = ts.length := by simp [mat,bill,OrderedOverlap.matrix]
  have hits (i : Nat) (hi : i < ts.length) (a : Bits s) (fit : a ∈ worlds s base) :
      a ∈ event i ↔ signature ts[i].1 (extend s a) ∈ ts[i].2 := by
    have pick : tabs.getD i ([],[]) = restrict p ts[i] := by
      simp [tabs,List.getD_eq_getElem?_getD,hi]
    unfold event OrderedOverlap.tableEvent
    rw [pick]
    exact (Finset.mem_filter.trans (and_iff_right fit)).trans
      (List.mem_toFinset.trans (restricted_event (mem_worlds.mp fit) size (shape _ (List.getElem_mem hi)).2))
  constructor
  · intro yes a fit
    let r : Bits s := fun k => a k
    have rr : r ∈ worlds s base := restrict_world baseScope fit
    obtain ⟨i,hi,atI⟩ := OrderedOverlap.covers_sound measures yes r rr
    have range : i < ts.length := idx ▸ hi
    have H : restrict p ts[i] ∈ tabs := List.mem_map_of_mem (List.getElem_mem range)
    have scopeI : Covered s ts[i].1 := charts (restrict p ts[i]) H
    exact ⟨ts[i],List.getElem_mem range,
      by simpa only [r,TwoKernels.scope_signature scopeI] using (hits i range r rr).mp atI⟩
  · intro j i hj hi always
    refine OrderedOverlap.covers_of_pair measures (idx.symm ▸ hj) hi ?_
    intro a fit
    rcases always (extend s a) (mem_worlds.mp fit) with left | right
    · exact Finset.mem_union.mpr (Or.inl ((hits j hj a fit).mpr left))
    · exact Finset.mem_union.mpr (Or.inr ((hits i (hi.trans hj) a fit).mpr right))

#print axioms certified_properties
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover
