import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearProbeNative
import ResidualNAEClosureBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source rowHolds)
open NAE (Hypergraph ThreeUniform LargeUnions Agrees degree)

def Supports (edges : Hypergraph) (orient : Finset Nat → Triple) : Prop :=
  ∀ e ∈ edges, (Names (orient e)).toFinset = e

noncomputable def orientedRows (edges : Hypergraph) (orient : Finset Nat → Triple) : Form :=
  edges.toList.map orient

theorem source_oriented {edges : Hypergraph} {orient : Finset Nat → Triple} {a : Nat → Bool} :
    Source (orientedRows edges orient) a ↔ ∀ e ∈ edges, rowHolds (orient e) a := by
  constructor
  · intro model e he
    exact model _ (List.mem_map_of_mem (Finset.mem_toList.mpr he))
  · intro model r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact model e (Finset.mem_toList.mp he)

theorem oriented_nodup {edges : Hypergraph} {orient : Finset Nat → Triple} (size : ThreeUniform edges)
    (shape : Supports edges orient) {e : Finset Nat} (he : e ∈ edges) :
    (Names (orient e)).Nodup := by
  have count : (Names (orient e)).toFinset.card = (Names (orient e)).length := by
    rw [shape e he,size e he]
    rfl
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList (Names (orient e)))).mp count

theorem row_agrees {r : Triple} {a b : Nat → Bool} (model : rowHolds r a)
    (same : Agrees (Names r).toFinset a b) : rowHolds r b := by
  obtain ⟨x,y,z⟩ := r
  have hx := same x (by simp [Names,Pivot.rowNames])
  have hy := same y (by simp [Names,Pivot.rowNames])
  have hz := same z (by simp [Names,Pivot.rowNames])
  change b x = a x at hx
  change b y = a y at hy
  change b z = a z at hz
  change b x = b y ∨ b x = b z
  rw [hx,hy,hz]
  exact model

private theorem row_at_leaf {r : Triple} (unique : (Names r).Nodup) {v : Nat}
    (live : v ∈ (Names r).toFinset) (a : Nat → Bool) :
    ∃ bit, rowHolds r (Function.update a v bit) := by
  obtain ⟨x,y,z⟩ := r
  have nd : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simpa [Names,Pivot.rowNames,List.nodup_cons,not_or,and_assoc] using unique
  simp only [Names,Pivot.rowNames,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl | rfl
  · exact ⟨a y,Or.inl (by simp [Function.update_of_ne nd.1.symm])⟩
  · exact ⟨a x,Or.inl (by simp [Function.update_of_ne nd.1])⟩
  · exact ⟨a x,Or.inr (by simp [Function.update_of_ne nd.2.1])⟩

private theorem oriented_transfer {edges : Hypergraph} {orient : Finset Nat → Triple}
    (shape : Supports edges orient) {e : Finset Nat} (he : e ∈ edges) {a b : Nat → Bool}
    (model : rowHolds (orient e) a) (stable : Agrees e a b) : rowHolds (orient e) b := by
  apply row_agrees model
  rw [shape e he]
  exact stable

theorem extend_oriented (edges : Hypergraph) (orient : Finset Nat → Triple)
    (s : Finset Nat) (a : Nat → Bool) (size : ThreeUniform edges) (shape : Supports edges orient)
    (expand : LargeUnions edges edges.card)
    (known : ∀ e ∈ edges, e ⊆ s → rowHolds (orient e) a)
    (sparse : s.card ≤ 2 ∨ ∀ e ∈ edges, e ⊆ s ∨ (e ∩ s).card ≤ 1) :
    ∃ b, Agrees s a b ∧ ∀ e ∈ edges, rowHolds (orient e) b := by
  classical
  induction edges using Finset.strongInduction with
  | H edges ih =>
    by_cases empty : edges = ∅
    · exact ⟨a,fun _ _ => rfl,by simp [empty]⟩
    have live : edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    have remove (e : Finset Nat) (he : e ∈ edges) :
        ∃ b, Agrees s a b ∧ ∀ q ∈ edges.erase e, rowHolds (orient q) b := by
      have sub := Finset.erase_subset e edges
      refine ih (edges.erase e) (Finset.erase_ssubset he) ?_ ?_ ?_ ?_ ?_
      · exact fun q hq => size q (sub hq)
      · exact fun q hq => shape q (sub hq)
      · exact fun t incl nonempty small =>
          expand t (incl.trans sub) nonempty (small.trans (Finset.card_le_card sub))
      · exact fun q hq => known q (sub hq)
      · exact sparse.imp id (fun test q hq => test q (sub hq))
    by_cases ready : ∃ e ∈ edges, e ⊆ s
    · obtain ⟨e,he,inside⟩ := ready
      obtain ⟨b,stable,holds⟩ := remove e he
      refine ⟨b,stable,fun q hq => ?_⟩
      by_cases same : q = e
      · subst q
        exact oriented_transfer shape he (known e he inside) (fun v hv => stable v (inside hv))
      · exact holds q (Finset.mem_erase.mpr ⟨same,hq⟩)
    have total := expand edges (fun _ h => h) live le_rfl
    have leaf : ∃ e ∈ edges, ∃ v ∈ e, v ∉ s ∧ degree edges v = 1 := by
      rcases sparse with small | one
      · exact NAE.leaf_off_boundary edges s size live total small
      · exact NAE.leaf_when_one_pin_per_support edges s size total
          (fun e he => (one e he).resolve_left (fun all => ready ⟨e,he,all⟩))
    obtain ⟨e,he,v,hv,outside,once⟩ := leaf
    obtain ⟨b,stable,holds⟩ := remove e he
    obtain ⟨bit,last⟩ := row_at_leaf (oriented_nodup size shape he) ((shape e he).symm ▸ hv) b
    refine ⟨Function.update b v bit,?_,?_⟩
    · intro w hw
      have different : w ≠ v := fun eq => outside (eq ▸ hw)
      rw [Function.update_of_ne different,stable w hw]
    · intro q hq
      by_cases eq : q = e
      · exact eq.symm ▸ last
      · have other := Finset.mem_erase.mpr ⟨eq,hq⟩
        apply oriented_transfer shape hq (holds q other)
        intro w hw
        have different : w ≠ v := fun same => NAE.leaf_occurs_once he hv once q other (same ▸ hw)
        exact Function.update_of_ne different bit b

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
