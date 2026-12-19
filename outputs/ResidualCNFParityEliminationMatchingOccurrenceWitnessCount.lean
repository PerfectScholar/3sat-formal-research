import ResidualCNFParityEliminationMatchingOccurrenceWitness

/-! Every compatible witness, rather than only a repaired optimum, already
uses all component labels of the repeated-name split image. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ChoiceCapacity
open ChoicePair (Choice)

set_option maxHeartbeats 2700000
set_option maxRecDepth 12400

def chosenOption {f : ParityCNF} (p : MenuPicks f) (i : Fin (liveMenus f).length) : Choice :=
  (i.val,(p i).val)

def usedLabels (f : ParityCNF) (p : MenuPicks f) : Finset Choice :=
  Finset.univ.image (fun i => componentLabel f (chosenOption p i))

def chosenLabelRows (f : ParityCNF) (p : MenuPicks f) (c : Choice) : Finset (Fin (liveMenus f).length) :=
  Finset.univ.filter fun i => componentLabel f (chosenOption p i) = c

def doubledLabels (f : ParityCNF) (p : MenuPicks f) : Finset Choice :=
  (usedLabels f p).filter fun c => (chosenLabelRows f p c).card = 2

theorem menu_labels_card_of_cover {g : CNF Nat} (w : WidthThree g) (cap : ∀ v, g.vars.count v ≤ 3)
    (distinct : DistinctClauseNames g) (both : BothSigns g) (orig : Positions g)
    (covers : ∀ v ∈ g.vars, ∃ i, (selected orig i).1 = v) :
    (usedLabels (guarded g) (slotsToMenus w orig)).card = g.numVars := by
  classical
  let p := slotsToMenus w orig
  let labels := usedLabels (guarded g) p
  let decode (c : Choice) := variableAt g c.2.1
  have act (i : MenuIndex g) :
      chosenOption p i = sourceChoice w i (orig (sourceRow w i)) :=
    slotsToMenus_choice w orig i
  have tag_eq (i : MenuIndex g) :
      decode (componentLabel (guarded g) (chosenOption p i)) = (selected orig (sourceRow w i)).1 := by
    change variableAt g (componentLabel (guarded g) (chosenOption p i)).2.1 = (selected orig (sourceRow w i)).1
    rw [act]
    exact source_label_decodes (f := g) w i (orig (sourceRow w i))
  have names : labels.image decode = g.vars.toFinset := by
    ext v
    constructor
    · intro found
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp found
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      rw [tag_eq]
      exact List.mem_toFinset.mpr (selected_var_mem orig (sourceRow w i))
    · intro live
      obtain ⟨r,sign⟩ := covers v (List.mem_toFinset.mp live)
      obtain ⟨i,source⟩ := (sourceRow_bijective w).2 r
      exact Finset.mem_image.mpr ⟨componentLabel (guarded g) (chosenOption p i),
        Finset.mem_image_of_mem _ (Finset.mem_univ i),(tag_eq i).trans (source.symm ▸ sign)⟩
  have inj : Set.InjOn decode labels := by
    intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    change decode (componentLabel (guarded g) (chosenOption p i)) =
      decode (componentLabel (guarded g) (chosenOption p j)) at eq
    rw [tag_eq,tag_eq] at eq
    rw [act,act]
    exact source_same_label (f := g) w cap distinct both (i := i) (q := j)
      (j := orig (sourceRow w i)) (k := orig (sourceRow w j)) eq
  calc
    labels.card = (labels.image decode).card := (Finset.card_image_of_injOn inj).symm
    _ = g.numVars := congrArg Finset.card names

theorem every_numbered_menu_uses_all_labels {f : CNF Nat} (width : WidthThree f)
    (repeated : RepeatedNames f) (p : MenuPicks (boundedImage f))
    (ok : CompatibleMenus (boundedImage f) p) :
    (usedLabels (boundedImage f) p).card = f.vars.length := by
  let w := (split_bounds f).1
  let orig := (slotsToMenus w).symm p
  have mapped : slotsToMenus w orig = p := (slotsToMenus w).apply_symm_apply p
  have legal : CompatibleSlots (toThreeSATThree f) orig := by
    apply (slotsToMenus_compatible w orig).mp
    rw [mapped]
    exact ok
  have size := menu_labels_card_of_cover w (split_bounds f).2
    (split_distinct_clause_names width repeated) (split_both_signs width) orig
    (numbered_witness_uses_all width orig legal)
  rw [mapped,split_numVars width] at size
  exact size

private def menuSystem (f : ParityCNF)
    (safe : respectsConflicts (labelFrame f) (ChoiceMatching.tags (labelFrame f) (pool f)) = true) :
    System (Fin (liveMenus f).length) Choice Choice where
  offers i a := a.1 = i.val ∧ a.2 ∈ (liveMenus f)[i.val]
  color := componentLabel f
  conflict a b := a ∈ pool f ∧ b ∈ pool f ∧ ChoiceMatching.conflict (labelFrame f) a b = true
  withinColor h := (respectsConflicts_exact _ _).mp safe _ h.1 _ h.2.1 h.2.2

private theorem chosen_fibre_le_two {f : ParityCNF} (p : MenuPicks f) (ok : CompatibleMenus f p)
    (safe : respectsConflicts (labelFrame f) (ChoiceMatching.tags (labelFrame f) (pool f)) = true)
    (cap : ThreePerLabel (labelFrame f) (pool f)) (c : Choice) :
    (chosenLabelRows f p c).card ≤ 2 := by
  by_contra excessive
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge excessive)
  have fits {r : Fin (liveMenus f).length} (used : r ∈ chosenLabelRows f p c) :
      chosenOption p r ∈ labelFibre (labelFrame f) (pool f) c := by
    have live : chosenOption p r ∈ pool f := pool_menu_iff.mpr ⟨r,rfl,(p r).property⟩
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr live,(Finset.mem_filter.mp used).2⟩
  have distinct {r s : Fin (liveMenus f).length} (neq : r ≠ s) : chosenOption p r ≠ chosenOption p s :=
    fun eq => neq (Fin.ext (congrArg (fun a : Choice => a.1) eq))
  have free (r s : Fin (liveMenus f).length) :
      ChoiceMatching.conflict (labelFrame f) (chosenOption p r) (chosenOption p s) ≠ true :=
    Bool.eq_false_iff.mp (ok r s)
  rcases one_compatible_pair safe cap (fits hi) (fits hj) (fits hi) (fits hk) (distinct ij)
    (distinct ik) (free i j) (free i k) with same | reverse
  · exact distinct jk same.2
  · exact distinct ik reverse.1

theorem doubled_labels_eq_excess {f : ParityCNF} (p : MenuPicks f) (ok : CompatibleMenus f p)
    (safe : respectsConflicts (labelFrame f) (ChoiceMatching.tags (labelFrame f) (pool f)) = true)
    (cap : ThreePerLabel (labelFrame f) (pool f)) :
    (doubledLabels f p).card = (liveMenus f).length - (usedLabels f p).card := by
  have two : ∀ c : Choice, (fiber (menuSystem f safe) (chosenOption p) c).card ≤ 2 :=
    chosen_fibre_le_two p ok safe cap
  have counted := excess_eq_doubled (menuSystem f safe) (chosenOption p) two
  change Fintype.card (Fin (liveMenus f).length) - (usedLabels f p).card =
    (doubledLabels f p).card at counted
  rwa [Fintype.card_fin,eq_comm] at counted

theorem every_numbered_menu_doubles_source_count {f : CNF Nat} (width : WidthThree f)
    (repeated : RepeatedNames f) (p : MenuPicks (boundedImage f))
    (ok : CompatibleMenus (boundedImage f) p) :
    (doubledLabels (boundedImage f) p).card = f.length := by
  let image := boundedImage f
  obtain ⟨_,admit,small⟩ := boundedImage_keeps_class f
  have safe := (respectsConflicts_exact (labelFrame image) (pool image)).mpr
    (fun _ ha _ hb edge => conflict_label_eq (f := image) admit small ha hb edge)
  have cap : ThreePerLabel (labelFrame image) (pool image) := componentFibre_card_le (f := image) admit small
  have counted := doubled_labels_eq_excess (f := image) p ok safe cap
  rw [every_numbered_menu_uses_all_labels width repeated p ok] at counted
  have rows := guarded_menus_count (split_bounds f).1
  change (liveMenus image).length = (toThreeSATThree f).length at rows
  rw [rows,length_toThreeSATThree f width,Nat.add_sub_cancel] at counted
  exact counted

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
