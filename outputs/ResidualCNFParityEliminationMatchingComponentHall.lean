import ResidualCNFParityEliminationMatchingComponentLabels
import Mathlib.Combinatorics.Hall.Basic

/-! A conservative matching needs only the implication from a conflict to a common label. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open ChoicePair
open scoped BigOperators

set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

def respectsConflicts (table : CNF Nat) (marked : List ChoiceMatching.Tag) : Bool :=
  marked.all fun a => marked.all fun b =>
    !ChoiceMatching.conflict table a.1 b.1 || (a.2 == b.2)

theorem respectsConflicts_exact (table : CNF Nat) (cs : List Choice) :
    respectsConflicts table (ChoiceMatching.tags table cs) = true ↔
      ∀ a ∈ cs, ∀ b ∈ cs, ChoiceMatching.conflict table a b = true →
        ChoiceMatching.label table cs a = ChoiceMatching.label table cs b := by
  simp only [respectsConflicts,ChoiceMatching.tags,List.all_eq_true,List.forall_mem_map,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro respects a ha b hb edge
    exact (respects a ha b hb).resolve_left (by rw [edge]; decide)
  · intro respects a ha b hb
    cases edge : ChoiceMatching.conflict table a b
    · exact Or.inl rfl
    · exact Or.inr (respects a ha b hb edge)

private abbrev menus (f : ParityCNF) := choices (Fundamental.prepare f)
private abbrev Index (f : ParityCNF) := Fin (menus f).length

def componentLists (f : ParityCNF) : ChoiceMatching.Lists :=
  ChoiceMatching.lists (ChoiceMatching.tags (labelFrame f) (pool f)) (menus f).zipIdx

theorem componentLists_length (f : ParityCNF) : (componentLists f).length = (menus f).length := by
  simp [componentLists,ChoiceMatching.lists]

private theorem color_at {f : ParityCNF} (i : Index f) (c : Choice) :
    c ∈ (componentLists f)[i.val]'((componentLists_length f).symm ▸ i.isLt) ↔
      ∃ l ∈ (menus f)[i.val], componentLabel f (i.val,l) = c := by
  have atIndex := ChoiceMatching.at_zip (menus f) i
  simpa [componentLists,ChoiceMatching.lists,List.getElem_zipIdx,componentLabel,pool,offer]
    using (ChoiceMatching.mark_mem (table := labelFrame f) (c := c) atIndex)

private theorem conservative_model {f : ParityCNF}
    (safe : respectsConflicts (labelFrame f) (ChoiceMatching.tags (labelFrame f) (pool f)) = true)
    (matchable : ChoiceMatching.Matchable (componentLists f)) :
    Model ((menus f).zipIdx,initialRelation (labelFrame f) (pool f)) := by
  classical
  obtain ⟨pick,distinct,used⟩ := matchable
  let index (i : Index f) := Fin.cast (componentLists_length f).symm i
  have repr (i : Index f) :
      ∃ l ∈ (menus f)[i.val], componentLabel f (i.val,l) = pick (index i) :=
    (color_at i _).mp (used (index i))
  let w (j : Nat) : Literal Nat := if h : j < (menus f).length then (repr ⟨j,h⟩).choose else (0,false)
  have desc (i : Index f) :
      w i.val ∈ (menus f)[i.val] ∧ componentLabel f (i.val,w i.val) = pick (index i) := by
    simpa only [w,dite_eq_left i.isLt] using (repr i).choose_spec
  have forDomain (d : Domain) (hd : d ∈ (menus f).zipIdx) :
      ∃ hi : d.2 < (menus f).length,
        w d.2 ∈ d.1 ∧ componentLabel f (offer d (w d.2)) = pick (index ⟨d.2,hi⟩) := by
    obtain ⟨hi,read⟩ := ChoiceMatching.read_zip hd
    exact ⟨hi,read ▸ (desc ⟨d.2,hi⟩).1,(desc ⟨d.2,hi⟩).2⟩
  refine ⟨w,fun d hd => (forDomain d hd).choose_spec.1,?_⟩
  intro d hd e he apart
  obtain ⟨i,hasD,eqD⟩ := forDomain d hd
  obtain ⟨j,hasE,eqE⟩ := forDomain e he
  have liveD := offer_mem hd hasD
  have liveE := offer_mem he hasE
  apply (allowed_initialized ..).mpr
  refine ⟨liveD,liveE,?_⟩
  cases blocked : ChoicePath.compatible (labelFrame f) (w d.2) (w e.2) with
  | true => exact blocked
  | false =>
    have edge : ChoiceMatching.conflict (labelFrame f) (offer d (w d.2)) (offer e (w e.2)) = true := by
      simp [ChoiceMatching.conflict,offer,apart,blocked]
    have same := (respectsConflicts_exact ..).mp safe _ liveD _ liveE edge
    have eq := distinct (eqD.symm.trans (same.trans eqE))
    exact (apart (congrArg Fin.val eq)).elim

def positiveAttempt (s : CanonicalResidual.AffineAbsorption.State) : Option Bool :=
  let ds := (choices s).zipIdx
  let marked := ChoiceMatching.tags s.2 (options ds)
  if respectsConflicts s.2 marked && ChoiceMatching.decideMatch (ChoiceMatching.lists marked ds)
  then some true else none

def componentProbe (f : ParityCNF) : Option Bool :=
  if shapeCheck f then
    let s := Fundamental.prepare f
    if ready s then positiveAttempt s else none
  else none

theorem componentProbe_sound {f : ParityCNF} {b : Bool} (hit : componentProbe f = some b) :
    b = true ∧ ∃ a, parityEval f a = true := by
  by_cases shape : shapeCheck f = true
  · rw [componentProbe,ite_eq_left shape] at hit
    by_cases readyB : ready (Fundamental.prepare f) = true
    · rw [ite_eq_left readyB] at hit
      change (if respectsConflicts (labelFrame f) (ChoiceMatching.tags (labelFrame f) (pool f)) &&
        ChoiceMatching.decideMatch (componentLists f) then some true else none) = some b at hit
      split at hit
      · rename_i passed
        obtain ⟨safe,complete⟩ := Bool.and_eq_true_iff.mp passed
        have model := conservative_model safe ((ChoiceMatching.decideMatch_exact _).mp complete)
        obtain ⟨distinct,positive⟩ := Bool.and_eq_true_iff.mp readyB
        have pos := (positiveCheck_exact _).mp positive
        have solved := (demands_exact (of_decide_eq_true distinct) pos).mp ((choices_model_exact pos).mp model)
        exact ⟨(Option.some.inj hit).symm,
          (prepare_sat ((shapeCheck_exact _).mp shape)).mp ((Fundamental.prepare_equiv f).mp solved)⟩
      · cases hit
    · rw [ite_eq_right readyB] at hit
      cases hit
  · rw [componentProbe,ite_eq_right shape] at hit
    cases hit

theorem componentProbe_of_matchable {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (cap : SmallComponents f)
    (matching : ChoiceMatching.Matchable (componentLists f)) : componentProbe f = some true := by
  have shapeB := (shapeCheck_exact _).mpr shape
  have safe := (respectsConflicts_exact (labelFrame f) (pool f)).mpr
    (fun _ ha _ hb edge => conflict_label_eq admit cap ha hb edge)
  have matched := (ChoiceMatching.decideMatch_exact _).mpr matching
  rw [componentProbe,ite_eq_left shapeB,ite_eq_left admit]
  change (if respectsConflicts (labelFrame f) (ChoiceMatching.tags (labelFrame f) (pool f)) &&
    ChoiceMatching.decideMatch (componentLists f) then some true else none) = some true
  simp [safe,matched]

def menuChoices (f : ParityCNF) (i : Index f) : Finset Choice :=
  ((menus f)[i.val].map fun l => (i.val,l)).toFinset

private theorem menuChoices_exact {f : ParityCNF} {i : Index f} {a : Choice} :
    a ∈ menuChoices f i ↔ a.1 = i.val ∧ a.2 ∈ (menus f)[i.val] := by
  simp only [menuChoices,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨l,used,rfl⟩
    exact ⟨rfl,used⟩
  · rintro ⟨atRow,used⟩
    exact ⟨a.2,used,Prod.ext atRow.symm rfl⟩

private theorem menuChoices_in_pool {f : ParityCNF} {i : Index f} {a : Choice}
    (used : a ∈ menuChoices f i) : a ∈ pool f := by
  obtain ⟨rowId,literal⟩ := menuChoices_exact.mp used
  have chosen := offer_mem (ChoiceMatching.at_zip (menus f) i) literal
  simpa only [pool,offer,←rowId,Prod.eta] using chosen

def optionCharge (f : ParityCNF) (a : Choice) : Nat :=
  6 / (componentFibre f (componentLabel f a)).card

def rowCharge (f : ParityCNF) (i : Index f) : Nat :=
  ∑ a ∈ menuChoices f i, optionCharge f a

private theorem menuColors_at {f : ParityCNF} (i : Index f) (c : Choice) :
    c ∈ (menuChoices f i).image (componentLabel f) ↔
      c ∈ (componentLists f)[i.val]'((componentLists_length f).symm ▸ i.isLt) := by
  rw [color_at]
  constructor
  · intro used
    obtain ⟨a,ha,label⟩ := Finset.mem_image.mp used
    obtain ⟨rowId,inMenu⟩ := menuChoices_exact.mp ha
    refine ⟨a.2,inMenu,?_⟩
    rwa [←rowId,Prod.eta]
  · rintro ⟨l,used,label⟩
    exact Finset.mem_image.mpr ⟨(i.val,l),menuChoices_exact.mpr ⟨rfl,used⟩,label⟩

private theorem fibre_charge_le (f : ParityCNF) (c : Choice) :
    (∑ a ∈ componentFibre f c, optionCharge f a) ≤ 6 := by
  classical
  have same (a : Choice) (member : a ∈ componentFibre f c) :
      optionCharge f a = 6 / (componentFibre f c).card := by
    have eq := (Finset.mem_filter.mp member).2
    simp [optionCharge,eq]
  rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul]
  simpa [Nat.mul_comm] using Nat.div_mul_le_self 6 (componentFibre f c).card

private theorem hall_charge_bound (f : ParityCNF) (s : Finset (Index f)) :
    (∑ i ∈ s, rowCharge f i) ≤ 6 * (s.biUnion fun i =>
      (menuChoices f i).image (componentLabel f)).card := by
  classical
  let opts := s.biUnion (menuChoices f)
  let labels := s.biUnion fun i => (menuChoices f i).image (componentLabel f)
  have disjoint : (s : Set (Index f)).PairwiseDisjoint (menuChoices f) := by
    intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro a hi hj
    exact different (Fin.ext ((menuChoices_exact.mp hi).1.symm.trans (menuChoices_exact.mp hj).1))
  have maps : ∀ a ∈ opts, componentLabel f a ∈ labels := by
    intro a used
    obtain ⟨i,inS,inMenu⟩ := Finset.mem_biUnion.mp used
    exact Finset.mem_biUnion.mpr ⟨i,inS,Finset.mem_image_of_mem _ inMenu⟩
  have costs (c : Choice) :
      (∑ a ∈ opts.filter (fun p => componentLabel f p = c), optionCharge f a) ≤ 6 := by
    apply le_trans ?_ (fibre_charge_le f c)
    apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro a used
    obtain ⟨inOpts,read⟩ := Finset.mem_filter.mp used
    obtain ⟨_,_,inMenu⟩ := Finset.mem_biUnion.mp inOpts
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (menuChoices_in_pool inMenu),read⟩
  calc
    _ = ∑ a ∈ opts, optionCharge f a := (Finset.sum_biUnion disjoint).symm
    _ = ∑ c ∈ labels, ∑ a ∈ opts.filter (fun p => componentLabel f p = c), optionCharge f a :=
      (Finset.sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ _ ∈ labels, 6 := Finset.sum_le_sum (fun c _ => costs c)
    _ = _ := by simp [labels,Nat.mul_comm]

theorem hall_deficit_le_charge_shortfall (f : ParityCNF) (s : Finset (Index f)) :
    6 * (s.card - (s.biUnion fun i => (menuChoices f i).image (componentLabel f)).card) ≤
      ∑ i ∈ s, (6 - rowCharge f i) := by
  classical
  have charged := hall_charge_bound f s
  have total : 6 * s.card ≤ (∑ i ∈ s, rowCharge f i) + ∑ i ∈ s, (6 - rowCharge f i) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ s, 6 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by omega)
  omega

private theorem component_matchable_of_hall (f : ParityCNF)
    (hall : ∀ s : Finset (Index f), s.card ≤
      (s.biUnion fun i => (menuChoices f i).image (componentLabel f)).card) :
    ChoiceMatching.Matchable (componentLists f) := by
  classical
  let opts (i : Index f) := (menuChoices f i).image (componentLabel f)
  obtain ⟨pick,distinct,used⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  let index (i : Fin (componentLists f).length) : Index f := Fin.cast (componentLists_length f) i
  refine ⟨pick ∘ index, distinct.comp (Fin.cast_injective _),fun i => ?_⟩
  exact (menuColors_at (index i) _).mp (used (index i))

theorem component_matchable_of_charge (f : ParityCNF) (charged : ∀ i : Index f, 6 ≤ rowCharge f i) :
    ChoiceMatching.Matchable (componentLists f) := by
  apply component_matchable_of_hall
  intro s
  have noShortfall : ∑ i ∈ s, (6 - rowCharge f i) = 0 := by
    exact Finset.sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (charged i))
  have bound := hall_deficit_le_charge_shortfall f s
  omega

theorem componentProbe_refusal_deficit {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (cap : SmallComponents f)
    (undecided : componentProbe f = none) :
    ∃ s : Finset (Index f), (s.biUnion fun i => (menuChoices f i).image (componentLabel f)).card < s.card ∧
      6 ≤ ∑ i ∈ s, (6 - rowCharge f i) := by
  classical
  have fails : ¬ ChoiceMatching.Matchable (componentLists f) := by
    intro yes
    have hit := componentProbe_of_matchable shape admit cap yes
    rw [undecided] at hit
    cases hit
  have localDeficit := not_forall.mp (fails ∘ component_matchable_of_hall f)
  obtain ⟨s,hs⟩ := localDeficit
  have d := Nat.lt_of_not_ge hs
  have bound := hall_deficit_le_charge_shortfall f s
  exact ⟨s,d,by omega⟩

theorem ternary_menu_charge {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    (cap : SmallComponents f) (i : Index f) (large : 3 ≤ (menus f)[i.val].length) : 6 ≤ rowCharge f i := by
  classical
  have raw := menu_nodup admit (List.getElem_mem (l := menus f) i.isLt)
  have length : (menuChoices f i).card = (menus f)[i.val].length := by
    have nodup := raw.map (f := fun l => (i.val,l)) (fun _ _ h => congrArg Prod.snd h)
    rw [menuChoices,List.toFinset_card_of_nodup nodup,List.length_map]
  have weights (p : Choice) (used : p ∈ menuChoices f i) : 2 ≤ optionCharge f p := by
    have bound := componentFibre_card_le admit cap (componentLabel f p)
    have seen : p ∈ componentFibre f (componentLabel f p) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (menuChoices_in_pool used),rfl⟩
    exact (Nat.le_div_iff_mul_le (Finset.card_pos.mpr ⟨p,seen⟩)).mpr (by omega)
  have many : 2 * (menuChoices f i).card ≤ rowCharge f i := by
    simpa [rowCharge,Nat.mul_comm] using Finset.sum_le_sum weights
  omega

theorem componentProbe_of_charge {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (cap : SmallComponents f)
    (charges : ∀ i : Index f, 6 ≤ rowCharge f i) : componentProbe f = some true :=
  componentProbe_of_matchable shape admit cap (component_matchable_of_charge f charges)

theorem componentProbe_of_ternary_menus {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (cap : SmallComponents f)
    (sizes : ∀ i : Index f, 3 ≤ (menus f)[i.val].length) : componentProbe f = some true :=
  componentProbe_of_charge shape admit cap (fun i => ternary_menu_charge admit cap i (sizes i))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
