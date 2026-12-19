import ResidualSignedChoiceHallRowComponents
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sum

/-! Contract the already chosen row edges and retain the exact remaining capacity. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open Relation
open scoped BigOperators

variable {A B V K : Type*} [Fintype A] [Fintype B] [Fintype V]
  [DecidableEq A] [DecidableEq B] [DecidableEq V] [DecidableEq K]

def fibre (label : V → K) (k : K) : Finset V := Finset.univ.filter (fun v => label v = k)

omit [DecidableEq V] in
theorem mem_fibre {label : V → K} {k : K} {v : V} : v ∈ fibre label k ↔ label v = k := by simp [fibre]

def classes (base : A → Finset V) (label : V → K) : Prop :=
  ∀ v w, label v = label w ↔ ReflTransGen (touch base) v w

def joined (base : A → Finset V) (extra : B → Finset V) : A ⊕ B → Finset V := Sum.elim base extra

def projected (label : V → K) (extra : B → Finset V) (e : B) : Finset K := (extra e).image label

def room (base : A → Finset V) (label : V → K) (k : K) : Nat :=
  (fibre label k).card - (inside base (fibre label k)).card

def load (pick : B → K) (k : K) : Finset B := Finset.univ.filter (fun e => pick e = k)

def Fits (options : B → Finset K) (capacity : K → Nat) : Prop :=
  ∃ pick : B → K,(∀ e,pick e ∈ options e) ∧ ∀ k,(load pick k).card ≤ capacity k

omit [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V] [DecidableEq K] in
theorem base_edge_one_class {base : A → Finset V} {label : V → K} (correct : classes base label)
    {i : A} {v w : V} (left : v ∈ base i) (right : w ∈ base i) : label v = label w :=
  (correct v w).mpr (.single ⟨i,left,right⟩)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq V] in
private theorem fibre_inside_closed {base : A → Finset V} {extra : B → Finset V} {label : V → K}
    (correct : classes base label) {rows : Finset V} (closed : ClosedRows (joined base extra) rows)
    {k : K} (inUse : k ∈ rows.image label) : fibre label k ⊆ rows := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp inUse
  intro w placed
  have reaches := (correct v w).mp (mem_fibre.mp placed).symm
  have baseClosed : ClosedRows base rows := fun i near => closed (.inl i) near
  exact component_subset baseClosed hv (mem_component.mpr reaches)

omit [Fintype V] [DecidableEq A] [DecidableEq B] in
private theorem inside_joined (base : A → Finset V) (extra : B → Finset V) (rows : Finset V) :
    inside (joined base extra) rows = (inside base rows).disjSum (inside extra rows) := by
  ext e
  cases e <;> simp [mem_inside,joined]

omit [DecidableEq A] [DecidableEq B] in
theorem matching_gives_capacity {base : A → Finset V} {extra : B → Finset V} {label : V → K}
    (good : ∃ owner : A ⊕ B → V,Function.Injective owner ∧ ∀ e,owner e ∈ joined base extra e) :
    (∀ k,(inside base (fibre label k)).card ≤ (fibre label k).card) ∧ Fits (projected label extra) (room base label) := by
  obtain ⟨owner,injective,offered⟩ := good
  let pick (e : B) := label (owner (.inr e))
  have fit (k : K) : (inside base (fibre label k)).card + (load pick k).card ≤ (fibre label k).card := by
    let edges := (inside base (fibre label k)).disjSum (load pick k)
    have stays : Set.MapsTo owner (edges : Set (A ⊕ B)) (fibre label k) := by
      intro e used
      cases e with
      | inl i =>
        have insideBase : i ∈ inside base (fibre label k) := Finset.inl_mem_disjSum.mp used
        exact (mem_inside.mp insideBase) (offered (.inl i))
      | inr i =>
        have selected : i ∈ load pick k := Finset.inr_mem_disjSum.mp used
        exact mem_fibre.mpr ((Finset.mem_filter.mp selected).2)
    have count := Finset.card_le_card_of_injOn owner stays injective.injOn
    simpa [edges,Finset.card_disjSum] using count
  refine ⟨fun k => (Nat.le_add_right _ _).trans (fit k),pick,fun e => ?_,fun k => ?_⟩
  · exact Finset.mem_image.mpr ⟨owner (.inr e),offered (.inr e),rfl⟩
  · have enough := fit k
    unfold room
    omega

theorem capacity_gives_matching {base : A → Finset V} {extra : B → Finset V} {label : V → K}
    (correct : classes base label) (nonempty : ∀ i,(base i).Nonempty)
    (smallBase : ∀ i,(base i).card ≤ 2) (smallExtra : ∀ i,(extra i).card ≤ 2)
    (ok : ∀ k,(inside base (fibre label k)).card ≤ (fibre label k).card)
    (fit : Fits (projected label extra) (room base label)) :
    ∃ owner : A ⊕ B → V,Function.Injective owner ∧ ∀ e,owner e ∈ joined base extra e := by
  classical
  obtain ⟨pick,offered,under⟩ := fit
  have short : ∀ e,(joined base extra e).card ≤ 2 := fun e => Sum.rec smallBase smallExtra e
  apply (match_iff_closed_bound _ short).mpr
  intro rows closed
  let keys := rows.image label
  have keyFibres (k : K) (used : k ∈ keys) := fibre_inside_closed correct closed used
  let locate (i : A) := label (nonempty i).choose
  have base_tag (i : A) (v : V) (hv : v ∈ base i) : label v = locate i :=
    base_edge_one_class correct hv (nonempty i).choose_spec
  have baseInKeys : ∀ i ∈ inside base rows,locate i ∈ keys := by
    intro i used
    exact Finset.mem_image.mpr ⟨(nonempty i).choose,(mem_inside.mp used) (nonempty i).choose_spec,rfl⟩
  have extraInKeys : ∀ e ∈ inside extra rows,pick e ∈ keys := by
    intro e used
    obtain ⟨v,vEdge,picked⟩ := Finset.mem_image.mp (offered e)
    exact Finset.mem_image.mpr ⟨v,(mem_inside.mp used) vEdge,picked⟩
  have rowCount : rows.card = ∑ k ∈ keys,(fibre label k).card := by
    rw [Finset.card_eq_sum_card_image label rows]
    apply Finset.sum_congr rfl
    intro k active
    congr 1
    ext v
    simp only [Finset.mem_filter,mem_fibre]
    exact ⟨And.right,fun same => ⟨keyFibres k active (mem_fibre.mpr same),same⟩⟩
  have baseCount : (inside base rows).card = ∑ k ∈ keys,(inside base (fibre label k)).card := by
    rw [Finset.card_eq_sum_card_fiberwise baseInKeys]
    apply Finset.sum_congr rfl
    intro k active
    congr 1
    ext i
    simp only [Finset.mem_filter,mem_inside]
    constructor
    · rintro ⟨_,atKey⟩ v hv
      exact mem_fibre.mpr ((base_tag i v hv).trans atKey)
    · intro fits
      have key : label (nonempty i).choose = k := mem_fibre.mp (fits (nonempty i).choose_spec)
      exact ⟨fits.trans (keyFibres k active),key⟩
  have extraCount : (inside extra rows).card ≤ ∑ k ∈ keys,(load pick k).card := by
    rw [Finset.card_eq_sum_card_fiberwise extraInKeys]
    apply Finset.sum_le_sum
    intro k _
    apply Finset.card_le_card
    intro i used
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp used).2⟩
  rw [inside_joined,Finset.card_disjSum,baseCount,rowCount]
  refine (Nat.add_le_add_left extraCount _).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have known := ok k
  have allowed := under k
  unfold room at allowed
  omega

theorem contraction_exact {base : A → Finset V} {extra : B → Finset V} {label : V → K}
    (correct : classes base label) (nonempty : ∀ i,(base i).Nonempty)
    (smallBase : ∀ i,(base i).card ≤ 2) (smallExtra : ∀ i,(extra i).card ≤ 2) :
    (∃ owner : A ⊕ B → V,Function.Injective owner ∧ ∀ e,owner e ∈ joined base extra e) ↔
      (∀ k,(inside base (fibre label k)).card ≤ (fibre label k).card) ∧ Fits (projected label extra) (room base label) :=
  ⟨matching_gives_capacity,fun ⟨ok,fit⟩ => capacity_gives_matching correct nonempty smallBase smallExtra ok fit⟩

def uncovered (base : A → Finset V) : Finset V :=
  Finset.univ.filter (fun v => ¬ ∃ e,v ∈ base e)

omit [DecidableEq A] in
theorem mem_uncovered {base : A → Finset V} {v : V} :
    v ∈ uncovered base ↔ ¬ ∃ e,v ∈ base e := by simp [uncovered]

omit [Fintype A] [DecidableEq A] [DecidableEq V] [DecidableEq K] in
theorem uncovered_class_singleton {base : A → Finset V} {label : V → K} (correct : classes base label)
    {v w : V} (unserved : ¬ ∃ e,v ∈ base e) (same : label w = label v) : w = v := by
  have closed : ClosedRows base {v} := by
    rintro i ⟨w,there,atV⟩
    have equal := Finset.mem_singleton.mp atV
    exact (unserved ⟨i,equal ▸ there⟩).elim
  have reach := (correct v w).mp same.symm
  exact Finset.mem_singleton.mp (component_subset closed (Finset.mem_singleton_self _) (mem_component.mpr reach))

omit [DecidableEq A] in
theorem uncovered_has_one_slot {base : A → Finset V} {label : V → K} (correct : classes base label)
    (nonempty : ∀ i,(base i).Nonempty) {k : K} (used : k ∈ (uncovered base).image label) :
    room base label k = 1 := by
  obtain ⟨v,unserved,rfl⟩ := Finset.mem_image.mp used
  have absent := (Finset.mem_filter.mp unserved).2
  have one : fibre label (label v) = {v} := by
    ext w
    rw [mem_fibre,Finset.mem_singleton]
    exact ⟨uncovered_class_singleton correct absent,fun h => congrArg label h⟩
  have none : inside base (fibre label (label v)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e insideBase
    obtain ⟨w,offered⟩ := nonempty e
    have unique := (mem_inside.mp insideBase) offered
    rw [one] at unique
    exact absent ⟨e,(Finset.mem_singleton.mp unique) ▸ offered⟩
  rw [room,none,one]
  simp

omit [Fintype B] [DecidableEq B] [DecidableEq A] in
theorem coverage_exact {base : A → Finset V} {extra : B → Finset V} {label : V → K}
    (correct : classes base label) : (∀ v,∃ e,v ∈ joined base extra e) ↔
      ∀ k ∈ (uncovered base).image label,∃ e,k ∈ projected label extra e := by
  classical
  constructor
  · intro all k marked
    obtain ⟨v,known,rfl⟩ := Finset.mem_image.mp marked
    obtain ⟨e,used⟩ := all v
    cases e with
    | inl i => exact ((Finset.mem_filter.mp known).2 ⟨i,used⟩).elim
    | inr i => exact ⟨i,Finset.mem_image.mpr ⟨v,used,rfl⟩⟩
  · intro all v
    by_cases paid : ∃ i,v ∈ base i
    · obtain ⟨i,used⟩ := paid
      exact ⟨.inl i,used⟩
    · obtain ⟨e,paidClass⟩ := all (label v) (Finset.mem_image.mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,paid⟩,rfl⟩)
      obtain ⟨w,hit,same⟩ := Finset.mem_image.mp paidClass
      exact ⟨.inr e,(uncovered_class_singleton correct paid same) ▸ hit⟩

omit [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V] in
theorem reach_symm {base : A → Finset V} {u v : V} (path : ReflTransGen (touch base) u v) :
    ReflTransGen (touch base) v u := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,first,last⟩ := step
    exact (ReflTransGen.single ⟨i,last,first⟩).trans ih

omit [Fintype A] [DecidableEq A] [DecidableEq V] in
theorem component_eq_iff {base : A → Finset V} {v w : V} :
    component base v = component base w ↔ ReflTransGen (touch base) v w := by
  constructor
  · intro same
    apply mem_component.mp
    rw [same]
    exact mem_component.mpr .refl
  · intro trace
    apply Finset.Subset.antisymm
    · exact component_subset (component_closed base w) (mem_component.mpr (reach_symm trace))
    · exact component_subset (component_closed base v) (mem_component.mpr trace)

noncomputable def representative [LinearOrder V] (base : A → Finset V) (v : V) : V :=
  (component base v).min' ⟨v,mem_component.mpr .refl⟩

omit [Fintype A] [DecidableEq A] [DecidableEq V] in
theorem representative_exact [LinearOrder V] (base : A → Finset V) : classes base (representative base) := by
  intro v w
  constructor
  · intro same
    have leftMem : representative base v ∈ component base v := Finset.min'_mem _ _
    have rightMem : representative base w ∈ component base w := Finset.min'_mem _ _
    exact (mem_component.mp leftMem).trans (reach_symm (mem_component.mp (same.symm ▸ rightMem)))
  · intro trace
    unfold representative
    congr 1
    exact component_eq_iff.mpr trace

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
