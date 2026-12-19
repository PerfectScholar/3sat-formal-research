import ResidualChoiceBundleOrdinalCapacity
import ResidualSemanticSupportChoiceMatchingLayout
import Mathlib.Data.List.Forall2

/-! Use a menu as class representatives. An offer has a class when it conflicts
with exactly one representative. Retained classes are checked before applying Hall matching. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor

open Interface (Cell)
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)

abbrev Labeled := Bundle × Bundle
abbrev Row := Group × List Labeled
abbrev Entry := Offer × Bundle

def sole? (items : List Bundle) : Option Bundle :=
  if items.length == 1 then items.head? else none

def label (ls : Links) (anchor : Cell) (a : Offer) : Option Bundle :=
  if a.1 == anchor.1 then
    if anchor.2.contains a.2 then some a.2 else none
  else sole? (anchor.2.filter (fun r => !ls.contains (a,(anchor.1,r))))

def labeledMenu (ls : Links) (anchor a : Cell) : List Labeled :=
  a.2.filterMap (fun b => (label ls anchor (a.1,b)).map (b,·))

def projectRow (ls : Links) (anchor a : Cell) : Option Row :=
  let candidates := labeledMenu ls anchor a
  if candidates.length == a.2.length then some (a.1,candidates) else none

def project (ls : Links) (anchor : Cell) (cells : Family) : List Row :=
  cells.filterMap (projectRow ls anchor)

def entries (rows : List Row) : List Entry :=
  rows.flatMap (fun a => a.2.map (fun p => ((a.1,p.1),p.2)))

def safePair (ls : Links) (a b : Entry) : Bool :=
  (a.1.1 == b.1.1) || (a.2 != b.2) || !ls.contains (a.1,b.1)

def safe (ls : Links) (rows : List Row) : Bool :=
  let items := entries rows
  items.all (fun a => items.all (safePair ls a))

def code (palette : List Bundle) (b : Bundle) : Choice := (0,palette.idxOf b,false)

def labels (rows : List Row) : List (List Bundle) :=
  rows.map (fun a => a.2.map Prod.snd)

def matching (palette : List Bundle) (rows : List Row) : Lists :=
  (labels rows).map (List.map (code palette))

def attempt (ls : Links) (anchor : Cell) (cells : Family) : Bool :=
  let rows := project ls anchor cells
  distinctList (rows.map Prod.fst) && safe ls rows && !(decideMatch (matching anchor.2 rows))

def probe (board : Board) (anchor : Cell) : Bool :=
  attempt board.2 anchor (Ordinal.widthCells board.1 anchor.2.length) ||
    attempt board.2 anchor board.1

def reject (board : Board) : Bool := board.1.any (probe board)

private theorem sole_some {xs : List Bundle} {b : Bundle} (someVal : sole? xs = some b) : xs = [b] := by
  cases xs with
  | nil => simp [sole?] at someVal
  | cons a rest =>
    cases rest with
    | nil =>
      have eq : a = b := by simpa [sole?] using someVal
      simp [eq]
    | cons c rest => simp [sole?] at someVal

private theorem label_mem {ls : Links} {anchor : Cell} {a : Offer} {b : Bundle}
    (same : label ls anchor a = some b) : b ∈ anchor.2 := by
  unfold label at same
  split at same
  · split at same
    · obtain rfl := Option.some.inj same
      exact List.contains_iff_mem.mp (by assumption)
    · contradiction
  · have singleton := sole_some same
    exact (List.mem_filter.mp (show b ∈ anchor.2.filter _ from singleton.symm ▸ List.mem_singleton_self _)).1

private theorem labeledMenu_mem {ls : Links} {anchor a : Cell} {p : Labeled}
    (seen : p ∈ labeledMenu ls anchor a) : p.2 ∈ anchor.2 := by
  obtain ⟨b,_,mark⟩ := List.mem_filterMap.mp seen
  cases tag : label ls anchor (a.1,b) with
  | none => simp [tag] at mark
  | some q =>
    have same : (b,q) = p := by simpa [tag] using mark
    exact same ▸ label_mem tag

private theorem projectRow_shape {ls : Links} {anchor a : Cell} {r : Row}
    (hit : projectRow ls anchor a = some r) :
    r.1 = a.1 ∧ r.2 = labeledMenu ls anchor a ∧ r.2.length = a.2.length := by
  unfold projectRow at hit
  dsimp only at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact ⟨rfl,rfl,beq_iff_eq.mp (by assumption)⟩
  · contradiction

private theorem projects_every_choice {ls : Links} {anchor a : Cell} {r : Row} {b : Bundle}
    (hit : projectRow ls anchor a = some r) (available : b ∈ a.2) : ∃ c, (b,c) ∈ r.2 := by
  have row := projectRow_shape hit
  have complete : (labeledMenu ls anchor a).length = a.2.length := row.2.1 ▸ row.2.2
  have found := (List.filterMap_length_eq_length.mp complete) b available
  cases tag : label ls anchor (a.1,b) with
  | none => simp [tag] at found
  | some c =>
    rw [row.2.1]
    exact ⟨c,List.mem_filterMap.mpr ⟨b,available,by simp [tag]⟩⟩

private theorem code_unique {p : List Bundle} {x y : Bundle} (hx : x ∈ p)
    (same : code p x = code p y) : x = y :=
  (List.idxOf_inj hx).mp (congrArg (fun c : Choice => c.2.1) same)

def ClassMatchable (rows : List (List Bundle)) : Prop :=
  ∃ pick : Fin rows.length → Bundle, Function.Injective pick ∧ ∀ i, pick i ∈ rows[i.val]

theorem matcher_exact {palette : List Bundle} (rows : List (List Bundle))
    (within : ∀ a ∈ rows, ∀ b ∈ a, b ∈ palette) :
    Matchable (rows.map (List.map (code palette))) ↔ ClassMatchable rows := by
  classical
  let assigned := rows.map (List.map (code palette))
  have len : assigned.length = rows.length := by simp [assigned]
  let index : Fin assigned.length ≃ Fin rows.length := finCongr len
  have same (i : Fin assigned.length) : assigned[i.val] = rows[(index i).val].map (code palette) :=
    List.getElem_map (h := i.isLt)
  constructor
  · rintro ⟨pick,inj,seen⟩
    have lift (i : Fin rows.length) : ∃ b ∈ rows[i.val], code palette b = pick (index.symm i) := by
      have offered := seen (index.symm i)
      rw [same,congrArg (fun j : Fin rows.length => rows[j.val].map (code palette))
        (index.apply_symm_apply i)] at offered
      exact List.mem_map.mp offered
    let get (i : Fin rows.length) := Classical.choose (lift i)
    have info (i : Fin rows.length) : get i ∈ rows[i.val] ∧ code palette (get i) = pick (index.symm i) :=
      Classical.choose_spec (lift i)
    exact ⟨get,fun i j eq => index.symm.injective (inj ((info i).2.symm.trans
      ((congrArg (code palette) eq).trans (info j).2))),fun i => (info i).1⟩
  · rintro ⟨pick,inj,seen⟩
    refine ⟨fun i => code palette (pick (index i)),fun i j eq => ?_,fun i => ?_⟩
    · have fits := within _ (List.getElem_mem (index i).isLt) _ (seen (index i))
      exact index.injective (inj (code_unique fits eq))
    · rw [same]
      exact List.mem_map_of_mem (seen (index i))

theorem attempt_sound {board : Board} {anchor : Cell} {cells : Family}
    (available : cells ⊆ board.1) (rejects : attempt board.2 anchor cells = true) :
    ¬ Satisfies board.1 board.2 := by
  classical
  let rows := project board.2 anchor cells
  have checks : ((rows.map Prod.fst).Nodup ∧ safe board.2 rows = true) ∧
      decideMatch (matching anchor.2 rows) = false := by
    simpa only [attempt,Bool.and_eq_true,Bool.not_eq_true',distinctList,beq_iff_eq,
      List.nodup_iff_length_dedup_eq] using rejects
  rintro ⟨pick,selected,connected⟩
  have backed (r : Row) (hit : r ∈ rows) :
      ∃ a ∈ cells, projectRow board.2 anchor a = some r := List.mem_filterMap.mp hit
  have classOf (r : Row) (hit : r ∈ rows) : ∃ c, (pick r.1,c) ∈ r.2 := by
    obtain ⟨a,ha,matched⟩ := backed r hit
    have key := (projectRow_shape matched).1
    exact projects_every_choice matched (key ▸ selected a (available ha))
  let pickClass (i : Fin rows.length) : Bundle :=
    Classical.choose (classOf rows[i.val] (List.getElem_mem i.isLt))
  have paired (i : Fin rows.length) :
      (pick (rows[i.val]).1,pickClass i) ∈ (rows[i.val]).2 :=
    Classical.choose_spec (classOf rows[i.val] (List.getElem_mem i.isLt))
  have labelBounds : ∀ a ∈ labels rows, ∀ b ∈ a, b ∈ anchor.2 := by
    rintro a ha b hb
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨a,_,matched⟩ := backed row inRows
    exact labeledMenu_mem ((projectRow_shape matched).2.1 ▸ hp)
  have canMatch : ClassMatchable (labels rows) := by
    have len : (labels rows).length = rows.length := by simp [labels]
    let index : Fin (labels rows).length ≃ Fin rows.length := finCongr len
    refine ⟨pickClass ∘ index,?_,?_⟩
    · intro i j same
      by_contra ne
      let x := index i
      let y := index j
      have different : x.val ≠ y.val := fun eq => ne (index.injective (Fin.ext eq))
      have distinctKeys : (rows[x.val]).1 ≠ (rows[y.val]).1 := by
        intro eq
        apply different
        apply checks.1.1.eq_of_getElem_eq
          (show x.val < (rows.map Prod.fst).length by rw [List.length_map]; exact x.isLt)
          (show y.val < (rows.map Prod.fst).length by rw [List.length_map]; exact y.isLt)
        simpa only [List.getElem_map] using eq
      let a : Entry := (((rows[x.val]).1,pick (rows[x.val]).1),pickClass x)
      let b : Entry := (((rows[y.val]).1,pick (rows[y.val]).1),pickClass y)
      have ah : a ∈ entries rows := List.mem_flatMap.mpr
        ⟨_,List.getElem_mem x.isLt,List.mem_map_of_mem (paired x)⟩
      have bh : b ∈ entries rows := List.mem_flatMap.mpr
        ⟨_,List.getElem_mem y.isLt,List.mem_map_of_mem (paired y)⟩
      have approved := List.all_eq_true.mp (List.all_eq_true.mp checks.1.2 a ah) b bh
      have absent : (a.1,b.1) ∉ board.2 := by
        have notEqual : a.1.1 ≠ b.1.1 := distinctKeys
        have eq : a.2 = b.2 := same
        simpa [safePair,notEqual,eq] using approved
      obtain ⟨left,hl,readL⟩ := backed rows[x.val] (List.getElem_mem x.isLt)
      obtain ⟨right,hr,readR⟩ := backed rows[y.val] (List.getElem_mem y.isLt)
      have kl := (projectRow_shape readL).1
      have kr := (projectRow_shape readR).1
      apply absent
      exact (show left.1 ≠ right.1 from fun eq => distinctKeys (kl.trans (eq.trans kr.symm))) |> fun dif => by
        simpa only [a,b,kl,kr] using connected left (available hl) right (available hr) dif
    · intro i
      have shape : (labels rows)[i.val] = ((rows[(index i).val]).2.map Prod.snd) :=
        List.getElem_map (h := i.isLt)
      rw [shape]
      exact List.mem_map_of_mem (paired (index i))
  have yes := (decideMatch_exact _).mpr ((matcher_exact (labels rows) labelBounds).mpr canMatch)
  exact Bool.false_ne_true (checks.2.symm.trans yes)

theorem reject_sound {board : Board} (yes : reject board = true) : ¬ Satisfies board.1 board.2 := by
  obtain ⟨anchor,_,used⟩ := List.any_eq_true.mp yes
  exact ((Bool.or_eq_true _ _).mp used).elim (attempt_sound List.filter_sublist.subset)
    (attempt_sound (fun _ h => h))

theorem projected_labels_in_anchor (ls : Links) (anchor : Cell) (cells : Family) :
    ∀ a ∈ labels (project ls anchor cells), ∀ b ∈ a, b ∈ anchor.2 := by
  rintro a ha b hb
  obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨a,_,matched⟩ := List.mem_filterMap.mp inRows
  exact labeledMenu_mem ((projectRow_shape matched).2.1 ▸ hp)

def catalog (cells : Family) : List Offer := cells.flatMap offers

theorem attempt_depends_on_scope {before after : Links} {anchor : Cell} {cells : Family}
    (selected : anchor ∈ cells)
    (same : ∀ a ∈ catalog cells, ∀ b ∈ catalog cells, before.contains (a,b) = after.contains (a,b)) :
    attempt before anchor cells = attempt after anchor cells := by
  have inScope {a : Cell} (ha : a ∈ cells) {b : Bundle} (hb : b ∈ a.2) :
      (a.1,b) ∈ catalog cells :=
    List.mem_flatMap.mpr ⟨a,ha,(offers_exact _ _).mpr ⟨rfl,hb⟩⟩
  have sameRows : project before anchor cells = project after anchor cells := by
    apply List.filterMap_congr
    intro a ha
    have sameMenus : labeledMenu before anchor a = labeledMenu after anchor a := by
      apply List.filterMap_congr
      intro b hb
      unfold label
      split
      · rfl
      · have sameFilter : anchor.2.filter (fun c => !before.contains ((a.1,b),(anchor.1,c))) =
            anchor.2.filter (fun c => !after.contains ((a.1,b),(anchor.1,c))) := by
          apply List.filter_congr
          intro c hc
          rw [same (a.1,b) (inScope ha hb) (anchor.1,c) (inScope selected hc)]
        rw [sameFilter]
    simp only [projectRow,sameMenus]
  have originated (e : Entry) (he : e ∈ entries (project after anchor cells)) : e.1 ∈ catalog cells := by
    obtain ⟨row,hr,there⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp there
    obtain ⟨a,ha,read⟩ := List.mem_filterMap.mp hr
    obtain ⟨key,menu,_⟩ := projectRow_shape read
    obtain ⟨b,hb,tag⟩ := List.mem_filterMap.mp (menu ▸ hp)
    cases localLabel : label after anchor (a.1,b) with
    | none => simp [localLabel] at tag
    | some c =>
      have pair : (b,c) = p := by simpa [localLabel] using tag
      simpa only [← pair,key] using inScope ha hb
  unfold attempt
  rw [sameRows]
  have safeSame : safe before (project after anchor cells) = safe after (project after anchor cells) := by
    apply Bool.eq_iff_iff.mpr
    simp only [safe,List.all_eq_true]
    exact forall_congr' (fun a => forall_congr' (fun ha => forall_congr' (fun b =>
      forall_congr' (fun hb => by rw [safePair,safePair,same a.1 (originated a ha) b.1 (originated b hb)]))))
  dsimp only
  rw [safeSame]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor
