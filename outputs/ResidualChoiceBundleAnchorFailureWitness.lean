import ResidualChoiceBundleAnchorCapacity

/-! A failed anchor attempt need only exhibit an unsafe projected pair, or
show that all groups except the anchor are excluded from the projection. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor.Witness

open Interface (Cell)
open SemanticSupport.ChoiceMatching (Choice Matchable decideMatch_exact)

structure Queries where
  present : Offer → Offer → Bool
  absent : Offer → Offer → Bool

def Valid (q : Queries) (ls : Links) : Prop :=
  (∀ a b, q.present a b = true → (a,b) ∈ ls) ∧
  (∀ a b, q.absent a b = true → (a,b) ∉ ls)

def knownLabel (q : Queries) (anchor : Cell) (a : Offer) : Option (Option Bundle) :=
  if a.1 == anchor.1 then some (label [] anchor a)
  else if anchor.2.all (fun b => q.present a (anchor.1,b) || q.absent a (anchor.1,b)) then
    some (sole? (anchor.2.filter (fun b => q.absent a (anchor.1,b))))
  else none

theorem knownLabel_sound {q : Queries} {ls : Links} (sound : Valid q ls)
    {anchor : Cell} {a : Offer} {value : Option Bundle}
    (found : knownLabel q anchor a = some value) : label ls anchor a = value := by
  unfold knownLabel at found
  by_cases same : a.1 = anchor.1
  · simpa [label,same] using found
  have no : (a.1 == anchor.1) = false := by simp [same]
  simp only [no,Bool.false_eq_true,ite_false] at found
  split at found
  · rename_i known
    have exactBits : ∀ b ∈ anchor.2, q.absent a (anchor.1,b) = !ls.contains (a,(anchor.1,b)) := by
      intro b hb
      rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp known b hb) with yes | no
      · have has := List.contains_iff_mem.mpr (sound.1 _ _ yes)
        have misses : q.absent a (anchor.1,b) = false :=
          Bool.eq_false_iff.mpr (fun clear => sound.2 _ _ clear (sound.1 _ _ yes))
        simp only [misses,has,Bool.not_true]
      · have missing := sound.2 _ _ no
        simp [no,missing]
    have filters := List.filter_congr exactBits
    simpa only [label,no,Bool.false_eq_true,ite_false,← filters] using Option.some.inj found
  · contradiction

def ready (q : Queries) (anchor a : Cell) : Bool :=
  a.2.all (fun b => ((knownLabel q anchor (a.1,b)).getD none).isSome)

theorem ready_projects {q : Queries} {ls : Links} {anchor a : Cell}
    (sound : Valid q ls) (hit : ready q anchor a = true) :
    projectRow ls anchor a = some (a.1,labeledMenu ls anchor a) := by
  have complete : (labeledMenu ls anchor a).length = a.2.length := by
    apply List.filterMap_length_eq_length.mpr
    intro b hb
    have yes := List.all_eq_true.mp hit b hb
    cases h : knownLabel q anchor (a.1,b) with
    | none => simp [h] at yes
    | some lab =>
      have value := knownLabel_sound sound h
      cases lab with
      | none => simp [h] at yes
      | some c => simp [value]
  simp [projectRow,complete]

theorem omitted {q : Queries} {ls : Links} {anchor a : Cell}
    (sound : Valid q ls) {b : Bundle} (hb : b ∈ a.2)
    (noneHere : knownLabel q anchor (a.1,b) = some none) :
    projectRow ls anchor a = none := by
  have absent := knownLabel_sound sound noneHere
  have short : (labeledMenu ls anchor a).length ≠ a.2.length := by
    intro complete
    have would := List.filterMap_length_eq_length.mp complete b hb
    simp [absent] at would
  simp [projectRow,short]

def collision (q : Queries) (anchor a b : Cell) (x y : Bundle) : Bool :=
  (a.1 != b.1) && q.present (a.1,x) (b.1,y) &&
    (a.2.contains x && b.2.contains y) &&
    ready q anchor a && ready q anchor b &&
    ((knownLabel q anchor (a.1,x)).getD none).isSome &&
    (knownLabel q anchor (a.1,x) == knownLabel q anchor (b.1,y))

theorem collision_sound {q : Queries} {ls : Links} {anchor a b : Cell} {cells : Family}
    {x y : Bundle} (sound : Valid q ls) (ha : a ∈ cells) (hb : b ∈ cells)
    (hit : collision q anchor a b x y = true) : attempt ls anchor cells = false := by
  let tx := knownLabel q anchor (a.1,x)
  let ty := knownLabel q anchor (b.1,y)
  have facts : (((((a.1 ≠ b.1 ∧ q.present (a.1,x) (b.1,y) = true) ∧ (x ∈ a.2 ∧ y ∈ b.2)) ∧
      ready q anchor a = true) ∧ ready q anchor b = true) ∧ (tx.getD none).isSome = true) ∧ tx = ty := by
    simpa only [collision,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.contains_iff_mem,tx,ty] using hit
  have distinct := facts.1.1.1.1.1.1
  have has := sound.1 _ _ facts.1.1.1.1.1.2
  have readyA := ready_projects sound facts.1.1.1.2
  have readyB := ready_projects sound facts.1.1.2
  have resolve : ∃ c, tx = some (some c) := by
    cases h : tx with
    | none => simp [h] at facts
    | some state =>
      cases state with
      | none => simp [h] at facts
      | some c => exact ⟨c,rfl⟩
  obtain ⟨c,hc⟩ := resolve
  have useA : label ls anchor (a.1,x) = some c := knownLabel_sound sound hc
  have useB : label ls anchor (b.1,y) = some c := knownLabel_sound sound (facts.2.symm.trans hc)
  have entry (u : Cell) (offer : Bundle) (hu : u ∈ cells) (available : offer ∈ u.2)
      (ok : projectRow ls anchor u = some (u.1,labeledMenu ls anchor u))
      (tag : label ls anchor (u.1,offer) = some c) :
      ((u.1,offer),c) ∈ entries (project ls anchor cells) := by
    exact List.mem_flatMap.mpr ⟨_,List.mem_filterMap.mpr ⟨u,hu,ok⟩,
      List.mem_map.mpr ⟨(offer,c),List.mem_filterMap.mpr ⟨offer,available,by simp [tag]⟩,rfl⟩⟩
  have ae := entry a x ha facts.1.1.1.1.2.1 readyA useA
  have be := entry b y hb facts.1.1.1.1.2.2 readyB useB
  have bad : safe ls (project ls anchor cells) = false := by
    apply Bool.eq_false_iff.mpr
    intro safeYes
    have pair := List.all_eq_true.mp (List.all_eq_true.mp safeYes _ ae) _ be
    simp [safePair,distinct,has] at pair
  simp [attempt,bad]

def alone (q : Queries) (anchor : Cell) (cells : Family) : Bool :=
  (anchor.2.length != 0) &&
    cells.all (fun a => a == anchor || a.2.any (fun b => knownLabel q anchor (a.1,b) == some none))

theorem alone_sound {q : Queries} {ls : Links} {anchor : Cell} {cells : Family}
    (sound : Valid q ls) (selected : anchor ∈ cells) (unique : cells.Nodup)
    (hit : alone q anchor cells = true) : attempt ls anchor cells = false := by
  have facts := (Bool.and_eq_true _ _).mp hit
  have nonempty : anchor.2 ≠ [] := List.ne_nil_of_length_pos
    (Nat.pos_of_ne_zero (bne_iff_ne.mp facts.1))
  let row : Row := (anchor.1,anchor.2.map (fun b => (b,b)))
  have selfTag (b : Bundle) (hb : b ∈ anchor.2) : label ls anchor (anchor.1,b) = some b := by
    simp [label,hb]
  have selfMenu : labeledMenu ls anchor anchor = row.2 := by
    change anchor.2.filterMap (fun b => (label ls anchor (anchor.1,b)).map (b,·)) =
      anchor.2.map (fun b => (b,b))
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro b hb
    simp [selfTag b hb]
  have selfProject : projectRow ls anchor anchor = some row := by
    simp [projectRow,selfMenu,row]
  have single : project ls anchor cells = [row] := by
    have equality : project ls anchor cells = cells.filterMap (fun a => if a = anchor then some row else none) := by
      apply List.filterMap_congr
      intro a ha
      by_cases eq : a = anchor
      · simp [eq,selfProject]
      · have excludes := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp facts.2 a ha)
        have dropped := excludes.resolve_left (by simp [eq])
        obtain ⟨b,hb,h⟩ := List.any_eq_true.mp dropped
        simp [eq,omitted sound hb (beq_iff_eq.mp h)]
    rw [equality]
    have singleton (scope : Family) (contains : anchor ∈ scope) (nd : scope.Nodup) :
        scope.filterMap (fun a => if a = anchor then some row else none) = [row] := by
      induction scope with
      | nil => simp at contains
      | cons a rest ih =>
        have sep := List.nodup_cons.mp nd
        rcases List.mem_cons.mp contains with rfl | later
        · have unused : rest.filterMap (fun b => if b = anchor then some row else none) = [] := by
            apply List.filterMap_eq_nil_iff.mpr
            intro b hb
            have ne : b ≠ anchor := fun eq => sep.1 (eq ▸ hb)
            simp [ne]
          simp only [List.filterMap_cons,ite_true,unused]
        · have ne : a ≠ anchor := fun eq => sep.1 (eq ▸ later)
          simp [ne,ih later sep.2]
    exact singleton cells selected unique
  have matchable : Matchable (matching anchor.2 [row]) := by
    rcases List.exists_mem_of_ne_nil anchor.2 nonempty with ⟨b,hb⟩
    have shape : matching anchor.2 [row] = [anchor.2.map (code anchor.2)] := by
      simp [matching,labels,row,Function.comp_def]
    rw [shape]
    refine ⟨fun _ => code anchor.2 b,?_ ,?_⟩
    · intro i j _
      apply Fin.ext
      exact (Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm
    · intro i
      simp [List.mem_map_of_mem hb]
  have yes := (decideMatch_exact _).mpr matchable
  simp [attempt,single,yes]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor.Witness
