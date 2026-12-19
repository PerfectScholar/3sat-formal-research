import ResidualInterfaceRepairs

/-! The existence problem for compatible local phases and a direct-change lower bound. -/
namespace CanonicalResidual.InterfaceRepairs

open Finset Cslib.Logic.PL InterfaceSplit

def CompatiblePhases (f : Key) (L : Finset Nat) : Prop :=
  ∃ p q : Row, Obligation.names p ⊆ L ∧ Obligation.names q ⊆ vars f \ L ∧
    CrossCovered f L p q ∧ Phase.check 0 (localKey f L) p = some ∅ ∧
      Phase.check 0 (localKey f (vars f \ L)) q = some ∅

def AdmissiblePhases (cap : Nat) (f : Key) (L : Finset Nat) : Prop :=
  ∃ p q : Row, ∃ g h : Key, Obligation.names p ⊆ L ∧ Obligation.names q ⊆ vars f \ L ∧
    CrossCovered f L p q ∧ Phase.check cap (localKey f L) p = some g ∧
      Phase.check cap (localKey f (vars f \ L)) q = some h

private def record (a : Nat → Bool) (D : Finset Nat) : Row := D.image fun v => (v,a v)

private theorem record_lit (a : Nat → Bool) {D : Finset Nat} {v : Nat} (named : v ∈ D) :
    (v,a v) ∈ record a D := Finset.mem_image.mpr ⟨v,named,rfl⟩

private theorem record_names (a : Nat → Bool) (D : Finset Nat) : Obligation.names (record a D) = D := by
  unfold Obligation.names record
  rw [Finset.image_image]
  exact Finset.image_id

private theorem record_consistent (a : Nat → Bool) (D : Finset Nat) : ¬ Tautological (record a D) := by
  rintro ⟨⟨v,s⟩,first,last⟩
  obtain ⟨u,_,eq⟩ := Finset.mem_image.mp first
  obtain ⟨w,_,other⟩ := Finset.mem_image.mp last
  obtain ⟨rfl,one⟩ := Prod.mk.inj eq
  obtain ⟨rfl,two⟩ := Prod.mk.inj other
  rw [one] at two
  cases s <;> contradiction

private theorem complete_local {cap : Nat} {g : Key} {D : Finset Nat} {a : Nat → Bool} (model : Holds a g)
    (scope : vars g ⊆ D) (live : (vars g).Nonempty) : Phase.check cap g (record a D) = some ∅ := by
  have noRows : Phase.restrictPlan g (record a D) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r found
    obtain ⟨c,known,apart,_⟩ := Phase.mem_restrictPlan.mp found
    obtain ⟨l,used,hit⟩ := model c known
    have active := scope (mem_vars.mpr ⟨c,known,l.2,used⟩)
    have marked : l ∈ record a D := by
      rcases l with ⟨v,s⟩
      change (v,s) ∈ record a D
      change a v = s at hit
      rw [← hit]
      exact record_lit a active
    exact Finset.disjoint_left.mp apart used marked
  have reduced : Phase.candidate cap g (record a D) = ∅ := by
    apply Finset.Subset.antisymm _ (Finset.empty_subset _)
    unfold Phase.candidate
    rw [← noRows]
    exact Separator.compact_subset _ _
  have vacuous : Covers (∅ : Key) g := by simp [Covers]
  have size : (vars (∅ : Key)).card < (vars g).card := by
    simpa [vars] using Finset.card_pos.mpr live
  simp [Phase.check,reduced,record_consistent,vacuous,size]

private theorem record_cover {f : Key} {L : Finset Nat} {a : Nat → Bool} (model : Holds a f) :
    CrossCovered f L (record a L) (record a (vars f \ L)) := by
  intro r seen
  obtain ⟨⟨v,s⟩,lit,holds⟩ := model r (Finset.mem_sdiff.mp seen).1
  change a v = s at holds
  rw [← holds] at lit
  apply Finset.not_disjoint_iff.mpr
  refine ⟨(v,a v),lit,?_⟩
  by_cases used : v ∈ L
  · exact Finset.mem_union_left _ (record_lit a used)
  · exact Finset.mem_union_right _ (record_lit a (Finset.mem_sdiff.mpr
      ⟨mem_vars.mpr ⟨r,(Finset.mem_sdiff.mp seen).1,a v,lit⟩,used⟩))

theorem compatible_iff_sat {f : Key} {L : Finset Nat}
    (hasLeft : (vars (localKey f L)).Nonempty) (hasRight : (vars (localKey f (vars f \ L))).Nonempty) :
    CompatiblePhases f L ↔ Sat f := by
  constructor
  · rintro ⟨p,q,l,r,covered,first,last⟩
    have yes : Sat (∅ : Key) := ⟨fun _ => false,by simp [Holds]⟩
    exact (split_witness first last l r covered).mpr ⟨yes,yes⟩
  · rintro ⟨a,model⟩
    refine ⟨record a L, record a (vars f \ L), (record_names _ _).le,(record_names _ _).le,record_cover model,?_,?_⟩
    · exact complete_local (fun r found => model r (Finset.mem_filter.mp found).1) (local_vars _ _) hasLeft
    · exact complete_local (fun r found => model r (Finset.mem_filter.mp found).1) (local_vars _ _) hasRight

theorem admissible_iff_sat {f : Key} {L : Finset Nat} (cap : Nat)
    (hasLeft : (vars (localKey f L)).Nonempty) (hasRight : (vars (localKey f (vars f \ L))).Nonempty)
    (easyL : Sat (localKey f L)) (easyR : Sat (localKey f (vars f \ L))) :
    AdmissiblePhases cap f L ↔ Sat f := by
  constructor
  · rintro ⟨p,q,g,h,insideL,insideR,cover,l,r⟩
    exact (split_witness l r insideL insideR cover).mpr
      ⟨(Phase.check_sound l).1.mpr easyL,(Phase.check_sound r).1.mpr easyR⟩
  · rintro ⟨a,model⟩
    have insideL : Obligation.names (record a L) ⊆ L := (record_names _ _).le
    have insideR : Obligation.names (record a (vars f \ L)) ⊆ vars f \ L := (record_names _ _).le
    refine ⟨_,_,∅,∅,insideL,insideR,record_cover model,?_,?_⟩
    · exact complete_local (fun r found => model r (Finset.mem_filter.mp found).1) (local_vars _ _) hasLeft
    · exact complete_local (fun r found => model r (Finset.mem_filter.mp found).1) (local_vars _ _) hasRight

theorem changed_name_lower {f : Key} {L : Finset Nat} {p q newP newQ : Row} {S : Key}
    (uncovered : S ⊆ missed f L p q)
    (separate : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (Obligation.names x) (Obligation.names y))
    (now : CrossCovered f L newP newQ) :
    S.card ≤ (Obligation.names ((newP ∪ newQ) \ (p ∪ q))).card := by
  classical
  let changes := Obligation.names ((newP ∪ newQ) \ (p ∪ q))
  have witness (r : ↥S) : ∃ v : ↥changes, v.val ∈ Obligation.names r.val := by
    obtain ⟨cross,no⟩ := Finset.mem_filter.mp (uncovered r.property)
    obtain ⟨l,used,mark⟩ := Finset.not_disjoint_iff.mp (now r.val cross)
    have edited := Finset.mem_sdiff.mpr ⟨mark,fun was => Finset.disjoint_left.mp no used was⟩
    exact ⟨⟨l.1,Obligation.mem_names.mpr ⟨l.2,edited⟩⟩,Obligation.mem_names.mpr ⟨l.2,used⟩⟩
  choose hit lives using witness
  have injective : Function.Injective hit := by
    intro x y same
    apply Subtype.ext
    by_contra diff
    have pos := congrArg Subtype.val same
    exact Finset.disjoint_left.mp (separate x.val x.property y.val y.property diff)
      (lives x) (pos.symm ▸ lives y)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective hit injective

end CanonicalResidual.InterfaceRepairs

#print axioms CanonicalResidual.InterfaceRepairs.compatible_iff_sat
#print axioms CanonicalResidual.InterfaceRepairs.admissible_iff_sat
#print axioms CanonicalResidual.InterfaceRepairs.changed_name_lower
