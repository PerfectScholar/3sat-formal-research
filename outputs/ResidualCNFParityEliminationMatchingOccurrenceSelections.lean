import ResidualCNFParityEliminationMatchingOccurrenceLabels

/-! Compatible selections of actual prepared ports retain exactly the signed source slots. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open Fundamental (key key_injective)

set_option maxHeartbeats 2800000
set_option maxRecDepth 12400

abbrev Positions {V : Type} (f : CNF V) := (i : Fin f.length) → Fin f[i.val].length

def selected {V : Type} {f : CNF V} (p : Positions f) (i : Fin f.length) : Literal V :=
  f[i.val][(p i).val]

def CompatibleSlots {V : Type} (f : CNF V) (p : Positions f) : Prop :=
  ∀ i j, (selected p i).1 = (selected p j).1 → (selected p i).2 = (selected p j).2

def SlotAgreement {V : Type} (f : CNF V) (p : Positions f) (a : V → Bool) : Prop :=
  ∀ i, a (selected p i).1 = (selected p i).2

theorem selected_mem {V : Type} {f : CNF V} (p : Positions f) (i : Fin f.length) :
    selected p i ∈ f[i.val] := List.getElem_mem (p i).isLt

theorem selected_var_mem {V : Type} {f : CNF V} (p : Positions f) (i : Fin f.length) :
    (selected p i).1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨_,List.getElem_mem i.isLt,_,selected_mem p i⟩

theorem slots_agreement_iff {V : Type} {f : CNF V} {p : Positions f} :
    CompatibleSlots f p ↔ ∃ a : V → Bool, SlotAgreement f p a := by
  classical
  constructor
  · intro legal
    let a (v : V) := decide (∃ i : Fin f.length, (selected p i).1 = v ∧ (selected p i).2 = true)
    refine ⟨a,fun i => ?_⟩
    cases polarity : (selected p i).2 with
    | true => exact decide_eq_true ⟨i,rfl,polarity⟩
    | false =>
      apply decide_eq_false
      rintro ⟨j,name,yes⟩
      exact Bool.false_ne_true (polarity.symm.trans ((legal i j name.symm).trans yes))
  · rintro ⟨a,fit⟩ i j eq
    exact (fit i).symm.trans ((congrArg a eq).trans (fit j))

theorem slots_agreement_model {V : Type} {f : CNF V} {p : Positions f} {a : V → Bool}
    (fits : SlotAgreement f p a) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c row
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp row
  exact (Clause.eval_eq_true_iff ..).mpr ⟨selected p ⟨i,hi⟩,selected_mem p ⟨i,hi⟩,by simpa using fits ⟨i,hi⟩⟩

theorem conflict_signs_exact {f : CNF Nat} (width : WidthThree f)
    {i q : MenuIndex f} {j : SlotIndex width i} {k : SlotIndex width q} (apart : i ≠ q) :
    ChoiceMatching.conflict (labelFrame (guarded f)) (sourceChoice width i j) (sourceChoice width q k) = true ↔
      (sourceLit width i j).1 = (sourceLit width q k).1 ∧
        (sourceLit width i j).2 ≠ (sourceLit width q k).2 := by
  constructor
  · intro edge
    have hit := clash_of_conflict (guarded_ready width) (sourceChoice_mem width i j) (sourceChoice_mem width q k) edge
    obtain ⟨a,ha,b,hb,name,sign,first,second⟩ := signed_origin_of_clash width hit
    have labelA := occurrence_at_key width ha (sourceOccurrence_mem width i j) first
    have labelB := occurrence_at_key width hb (sourceOccurrence_mem width q k) second
    change a.2 = sourceLit width i j at labelA
    change b.2 = sourceLit width q k at labelB
    rw [labelA,labelB] at name sign
    exact ⟨name,sign⟩
  · rintro ⟨name,sign⟩
    exact opposite_ports_block width (i := i) (q := q) (j := j) (k := k) apart name sign

abbrev Offered (f : ParityCNF) (i : Fin (liveMenus f).length) :=
  {l : Literal Nat // l ∈ (liveMenus f)[i.val]}

abbrev MenuPicks (f : ParityCNF) := (i : Fin (liveMenus f).length) → Offered f i

def CompatibleMenus (f : ParityCNF) (p : MenuPicks f) : Prop :=
  ∀ i j, ChoiceMatching.conflict (labelFrame f) (i.val,(p i).val) (j.val,(p j).val) = false

theorem menu_model_iff (f : ParityCNF) :
    ChoicePair.Model ((liveMenus f).zipIdx,ChoicePair.initialRelation (labelFrame f) (pool f)) ↔
      ∃ p : MenuPicks f, CompatibleMenus f p := by
  classical
  constructor
  · rintro ⟨w,offered,allowed⟩
    let p (i : Fin (liveMenus f).length) : Offered f i :=
      ⟨w i.val,offered _ (ChoiceMatching.at_zip _ i)⟩
    refine ⟨p,?_⟩
    intro i j
    by_cases same : i = j
    · subst j
      simp [ChoiceMatching.conflict]
    have different : i.val ≠ j.val := fun equal => same (Fin.ext equal)
    have within := allowed _ (ChoiceMatching.at_zip _ i) _ (ChoiceMatching.at_zip _ j) different
    have compatible := (ChoicePair.allowed_initialized ..).mp within |>.2.2
    change ChoicePath.compatible (labelFrame f) (w i.val) (w j.val) = true at compatible
    simp [ChoiceMatching.conflict,p,compatible]
  · rintro ⟨p,legal⟩
    let w (j : Nat) : Literal Nat := if h : j < (liveMenus f).length then (p ⟨j,h⟩).val else (0,false)
    have spec (d : ChoicePair.Domain) (hd : d ∈ (liveMenus f).zipIdx) :
        ∃ h : d.2 < (liveMenus f).length, w d.2 = (p ⟨d.2,h⟩).val ∧ w d.2 ∈ d.1 := by
      obtain ⟨h,read⟩ := ChoiceMatching.read_zip hd
      have value : w d.2 = (p ⟨d.2,h⟩).val := by simp [w,h]
      exact ⟨h,value,value.symm ▸ read ▸ (p ⟨d.2,h⟩).property⟩
    refine ⟨w,fun d hd => (spec d hd).choose_spec.2,?_⟩
    intro d hd e he diff
    obtain ⟨hi,readI,takesI⟩ := spec d hd
    obtain ⟨hj,readJ,takesJ⟩ := spec e he
    have no := legal ⟨d.2,hi⟩ ⟨e.2,hj⟩
    have together : ChoicePath.compatible (labelFrame f) (w d.2) (w e.2) = true := by
      simp [ChoiceMatching.conflict,diff,readI,readJ] at no ⊢
      exact no
    exact (ChoicePair.allowed_initialized ..).mpr
      ⟨ChoicePair.offer_mem hd takesI,ChoicePair.offer_mem he takesJ,together⟩

private noncomputable def changeRows {f : CNF Nat} (width : WidthThree f) :
    Positions f ≃ ((i : MenuIndex f) → SlotIndex width i) :=
  Equiv.piCongrLeft' (fun i : Fin f.length => Fin f[i.val].length) (rowEquiv width).symm

private def offerOfSlot {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) (j : SlotIndex width i) :
    Offered (guarded f) i :=
  ⟨(sourceChoice width i j).2,(menu_option_iff width i _).mpr ⟨j,rfl⟩⟩

private noncomputable def offeredEquiv {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) :
    SlotIndex width i ≃ Offered (guarded f) i := by
  refine Equiv.ofBijective (offerOfSlot width i) ⟨?_,?_⟩
  · intro u v eq
    have eqNames := congrArg (fun l : Offered (guarded f) i => l.val.1) eq
    have limit := width _ (List.getElem_mem (sourceRow width i).isLt)
    have slot := physical_injective (u.isLt.trans_le limit) (v.isLt.trans_le limit) (key_injective eqNames)
    exact Fin.ext (congrArg Prod.snd slot)
  · intro l
    obtain ⟨j,valid⟩ := (menu_option_iff width i l.val).mp l.property
    exact ⟨j,Subtype.ext valid.symm⟩

noncomputable def slotsToMenus {f : CNF Nat} (width : WidthThree f) :
    Positions f ≃ MenuPicks (guarded f) :=
  (changeRows width).trans (Equiv.piCongrRight (offeredEquiv width))

theorem slotsToMenus_choice {f : CNF Nat} (width : WidthThree f) (p : Positions f) (i : MenuIndex f) :
    (i.val,(slotsToMenus width p i).val) = sourceChoice width i (p (sourceRow width i)) := rfl

theorem slotsToMenus_compatible {f : CNF Nat} (width : WidthThree f) (p : Positions f) :
    CompatibleMenus (guarded f) (slotsToMenus width p) ↔ CompatibleSlots f p := by
  have apartKeys {i q : MenuIndex f} (sep : i ≠ q) :
      ChoiceMatching.conflict (labelFrame (guarded f))
        (i.val,(slotsToMenus width p i).val) (q.val,(slotsToMenus width p q).val) = true ↔
      (selected p (sourceRow width i)).1 = (selected p (sourceRow width q)).1 ∧
        (selected p (sourceRow width i)).2 ≠ (selected p (sourceRow width q)).2 := by
    rw [slotsToMenus_choice,slotsToMenus_choice]
    exact conflict_signs_exact width (j := p (sourceRow width i)) (k := p (sourceRow width q)) sep
  constructor
  · intro matchable i j names
    obtain ⟨s,readS⟩ := (sourceRow_bijective width).2 i
    obtain ⟨t,readT⟩ := (sourceRow_bijective width).2 j
    rw [←readS,←readT] at names ⊢
    by_cases eq : s = t
    · rw [eq]
    · by_contra different
      have conflict := (apartKeys eq).mpr ⟨names,different⟩
      rw [matchable s t] at conflict
      cases conflict
  · intro coherent i j
    by_cases eq : i = j
    · subst j
      simp [ChoiceMatching.conflict]
    · apply Bool.eq_false_iff.mpr
      intro conflict
      obtain ⟨name,sign⟩ := (apartKeys eq).mp conflict
      exact sign (coherent _ _ name)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
