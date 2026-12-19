import ResidualCNFParityEliminationMatchingComponentHall

/-! Two-hop labels with fibres of size at most three allow at most one unordered
compatible pair within a label, provided every conflict has a common label. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open ChoicePair

set_option maxHeartbeats 1800000
set_option maxRecDepth 11500

def labelFibre (table : CNF Nat) (options : List Choice) (label : Choice) : Finset Choice :=
  options.toFinset.filter fun a => ChoiceMatching.label table options a = label

def ThreePerLabel (table : CNF Nat) (options : List Choice) : Prop :=
  ∀ label, (labelFibre table options label).card ≤ 3

def checkThreePerLabel (marked : List ChoiceMatching.Tag) : Bool :=
  marked.all fun a => decide ((marked.filter (fun b => b.2 == a.2)).length ≤ 3)

theorem checkThreePerLabel_exact {table : CNF Nat} {options : List Choice} (clean : options.Nodup) :
    checkThreePerLabel (ChoiceMatching.tags table options) = true ↔ ThreePerLabel table options := by
  let label := ChoiceMatching.label table options
  have count (c : Choice) : ((ChoiceMatching.tags table options).filter fun b => b.2 == c).length =
      (labelFibre table options c).card := by
    rw [ChoiceMatching.tags,List.filter_map,List.length_map]
    change (options.filter fun a => label a == c).length = _
    have filterEq : (options.filter fun a => label a == c).toFinset = labelFibre table options c := by
      ext a
      simp [labelFibre,label]
    rw [←filterEq,List.toFinset_card_of_nodup (clean.filter _)]
  unfold ThreePerLabel checkThreePerLabel
  simp only [List.all_eq_true,ChoiceMatching.tags,List.forall_mem_map]
  constructor
  · intro h c
    by_cases empty : labelFibre table options c = ∅
    · simp [empty]
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hmem,eq⟩ := Finset.mem_filter.mp ha
    have bound := of_decide_eq_true (h a (List.mem_toFinset.mp hmem))
    change ((ChoiceMatching.tags table options).filter fun b => b.2 == label a).length ≤ 3 at bound
    rw [count] at bound
    change (labelFibre table options (ChoiceMatching.label table options a)).card ≤ 3 at bound
    exact eq ▸ bound
  · intro h a _
    apply decide_eq_true
    change ((ChoiceMatching.tags table options).filter fun b => b.2 == label a).length ≤ 3
    rw [count]
    exact h _

theorem representative_live {table : CNF Nat} {options : List Choice} {a : Choice}
    (ha : a ∈ options) : ChoiceMatching.label table options a ∈ options ∧
      ChoiceMatching.near table options a (ChoiceMatching.label table options a) = true := by
  unfold ChoiceMatching.label
  cases picked : options.find? (ChoiceMatching.near table options a) with
  | none => exact ⟨ha,by simp [ChoiceMatching.near]⟩
  | some b => exact ⟨List.mem_of_find?_eq_some picked,List.find?_some picked⟩

private theorem representative_agrees {table : CNF Nat} {options : List Choice}
    (safe : ∀ a ∈ options, ∀ b ∈ options, ChoiceMatching.conflict table a b = true →
      ChoiceMatching.label table options a = ChoiceMatching.label table options b)
    {a : Choice} (ha : a ∈ options) :
    ChoiceMatching.label table options (ChoiceMatching.label table options a) =
      ChoiceMatching.label table options a := by
  obtain ⟨hr,near⟩ := representative_live (table := table) ha
  simp only [ChoiceMatching.near,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at near
  rcases near with (same | ab) | ⟨m,hm,am,mb⟩
  · exact congrArg (ChoiceMatching.label table options) same.symm
  · exact (safe _ ha _ hr ab).symm
  · exact ((safe _ ha _ hm am).trans (safe _ hm _ hr mb)).symm

private theorem fibre_eq_three {table : CNF Nat} {options : List Choice}
    (cap : ThreePerLabel table options) {label a b m : Choice}
    (ha : a ∈ labelFibre table options label) (hb : b ∈ labelFibre table options label)
    (hm : m ∈ labelFibre table options label) (ab : a ≠ b) (am : a ≠ m) (bm : b ≠ m) :
    labelFibre table options label = {a,b,m} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · have count : ({a,b,m} : Finset Choice).card = 3 := by simp [ab,am,bm]
    rw [count]
    exact cap _

private theorem nonself {table : CNF Nat} {a b : Choice} (edge : ChoiceMatching.conflict table a b = true) :
    a ≠ b := by
  rintro rfl
  simp [ChoiceMatching.conflict] at edge

private theorem conflict_flip {table : CNF Nat} {a b : Choice} (h : ChoiceMatching.conflict table a b = true) :
    ChoiceMatching.conflict table b a = true :=
  (conflict_symm table b a).trans h

private theorem missing_pair_center {table : CNF Nat} {options : List Choice}
    (safe : ∀ a ∈ options, ∀ b ∈ options, ChoiceMatching.conflict table a b = true →
      ChoiceMatching.label table options a = ChoiceMatching.label table options b)
    (cap : ThreePerLabel table options) {label a b : Choice}
    (ha : a ∈ labelFibre table options label) (hb : b ∈ labelFibre table options label)
    (different : a ≠ b) (missing : ChoiceMatching.conflict table a b ≠ true) :
    ∃ m ∈ labelFibre table options label,
      ChoiceMatching.conflict table a m = true ∧ ChoiceMatching.conflict table b m = true := by
  obtain ⟨usedA,eqA⟩ := Finset.mem_filter.mp ha
  obtain ⟨usedB,eqB⟩ := Finset.mem_filter.mp hb
  have aLive := List.mem_toFinset.mp usedA
  have bLive := List.mem_toFinset.mp usedB
  have ⟨rLive,ar⟩ := representative_live (table := table) aLive
  have br := (representative_live (table := table) bLive).2
  have rr := representative_agrees safe aLive
  rw [eqA] at ar rLive rr
  rw [eqB] at br
  have rFibre : label ∈ labelFibre table options label :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr rLive,rr⟩
  simp only [ChoiceMatching.near,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at ar br
  have member {p m : Choice} (hp : p ∈ options) (pm : ChoiceMatching.conflict table p m = true)
      (hm : m ∈ options) (read : ChoiceMatching.label table options p = label) :
      m ∈ labelFibre table options label :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,(safe p hp m hm pm).symm.trans read⟩
  by_cases ra : a = label
  · rw [←ra] at br
    rcases br with (eq | edge) | ⟨m,hm,bm,ma⟩
    · exact (different eq.symm).elim
    · exact (missing (conflict_flip edge)).elim
    · exact ⟨m,member bLive bm hm eqB,conflict_flip ma,bm⟩
  by_cases rb : b = label
  · rw [←rb] at ar
    rcases ar with (eq | edge) | ⟨m,hm,am,mb⟩
    · exact (different eq).elim
    · exact (missing edge).elim
    · exact ⟨m,member aLive am hm eqA,am,conflict_flip mb⟩
  have fibre := fibre_eq_three cap ha hb rFibre different ra rb
  have arEdge : ChoiceMatching.conflict table a label = true := by
    rcases ar with (eq | edge) | ⟨m,hm,am,mr⟩
    · exact (ra eq).elim
    · exact edge
    · have got := member aLive am hm eqA
      rw [fibre] at got
      simp only [Finset.mem_insert,Finset.mem_singleton] at got
      rcases got with eq | eq | eq
      · exact (nonself am eq.symm).elim
      · exact (missing (eq ▸ am)).elim
      · exact (nonself mr eq).elim
  have brEdge : ChoiceMatching.conflict table b label = true := by
    rcases br with (eq | edge) | ⟨m,hm,bm,mr⟩
    · exact (rb eq).elim
    · exact edge
    · have got := member bLive bm hm eqB
      rw [fibre] at got
      simp only [Finset.mem_insert,Finset.mem_singleton] at got
      rcases got with eq | eq | eq
      · exact (missing (conflict_flip (eq ▸ bm))).elim
      · exact (nonself bm eq.symm).elim
      · exact (nonself mr eq).elim
  exact ⟨label,rFibre,arEdge,brEdge⟩

theorem one_compatible_pair {table : CNF Nat} {options : List Choice}
    (safe : respectsConflicts table (ChoiceMatching.tags table options) = true)
    (cap : ThreePerLabel table options) {label a b x y : Choice}
    (ha : a ∈ labelFibre table options label) (hb : b ∈ labelFibre table options label)
    (hx : x ∈ labelFibre table options label) (hy : y ∈ labelFibre table options label)
    (ab : a ≠ b) (xy : x ≠ y)
    (freeAB : ChoiceMatching.conflict table a b ≠ true)
    (freeXY : ChoiceMatching.conflict table x y ≠ true) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  obtain ⟨m,hm,am,bm⟩ := missing_pair_center ((respectsConflicts_exact _ _).mp safe) cap ha hb ab freeAB
  have amNe := nonself am
  have bmNe := nonself bm
  have fibre := fibre_eq_three cap ha hb hm ab amNe bmNe
  have endpoints {v w : Choice} (vLive : v ∈ labelFibre table options label)
      (wLive : w ∈ labelFibre table options label) (different : v ≠ w)
      (allowed : ChoiceMatching.conflict table v w ≠ true) : v = a ∨ v = b := by
    rw [fibre] at vLive wLive
    simp only [Finset.mem_insert,Finset.mem_singleton] at vLive wLive
    rcases vLive with eq | eq | rfl
    · exact Or.inl eq
    · exact Or.inr eq
    · rcases wLive with rfl | rfl | rfl
      · exact (allowed (conflict_flip am)).elim
      · exact (allowed (conflict_flip bm)).elim
      · exact (different rfl).elim
  have freeYX : ChoiceMatching.conflict table y x ≠ true :=
    fun edge => freeXY (conflict_flip edge)
  rcases endpoints hx hy xy freeXY with rfl | rfl <;>
    rcases endpoints hy hx xy.symm freeYX with rfl | rfl
  · exact (xy rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (xy rfl).elim

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
