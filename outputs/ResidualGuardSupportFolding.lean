import ResidualGuardSupportPacking

namespace CanonicalResidual.GuardSupport.Folding

open Packing (Within)

abbrev Pivot (α : Type) := α × α × α

def pairRow {α : Type} [DecidableEq α] (r : List α) (v u : α) : Bool :=
  (r.contains v && r.contains u) && r.all (fun p => decide (p = v) || decide (p = u))

theorem pairRow_exact {α : Type} [DecidableEq α] {r : List α} {v u : α} :
    pairRow r v u = true ↔ v ∈ r ∧ u ∈ r ∧ ∀ p ∈ r, p = v ∨ p = u := by
  simp [pairRow, List.all_eq_true, and_assoc]

def admissible {α : Type} [DecidableEq α] (f : List (List α)) (t : Pivot α) : Bool :=
  (!decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2)) &&
  f.any (fun r => pairRow r t.1 t.2.1) && f.any (fun r => pairRow r t.1 t.2.2) &&
  f.all (fun r => !r.contains t.1 || r.contains t.2.1 || r.contains t.2.2)

structure Valid {α : Type} [DecidableEq α] (f : List (List α)) (t : Pivot α) : Prop where
  center_ne_keep : t.1 ≠ t.2.1
  center_ne_drop : t.1 ≠ t.2.2
  ends_ne : t.2.1 ≠ t.2.2
  left : ∃ r ∈ f, pairRow r t.1 t.2.1 = true
  right : ∃ r ∈ f, pairRow r t.1 t.2.2 = true
  covered : ∀ r ∈ f, t.1 ∈ r → t.2.1 ∈ r ∨ t.2.2 ∈ r

theorem admissible_exact {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α} :
    admissible f t = true ↔ Valid f t := by
  simp only [admissible, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, and_assoc]
  constructor
  · rintro ⟨a,b,c,hl,hr,all⟩
    refine ⟨a,b,c,hl,hr,?_⟩
    intro r used on
    have h := all r used
    tauto
  · intro h
    refine ⟨h.center_ne_keep,h.center_ne_drop,h.ends_ne,h.left,h.right,?_⟩
    intro r used
    have claim := h.covered r used
    tauto

def cartesian (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

def candidates (f : List (List α)) : List (Pivot α) :=
  let xs := f.flatten
  cartesian xs (cartesian xs xs)

def choose {α : Type} [DecidableEq α] (f : List (List α)) : Option (Pivot α) :=
  (candidates f).find? (admissible f)

theorem choose_valid {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α}
    (found : choose f = some t) : Valid f t :=
  admissible_exact.mp (List.find?_some (p := admissible f) found)

def outside {α : Type} [DecidableEq α] (f : List (List α)) (v : α) : List (List α) :=
  f.filter (fun r => !r.contains v)

theorem mem_outside {α : Type} [DecidableEq α] {f : List (List α)} {v : α} {r : List α} :
    r ∈ outside f v ↔ r ∈ f ∧ v ∉ r := by
  simp [outside]

def identify {α : Type} [DecidableEq α] (t : Pivot α) (p : α) : α :=
  if p = t.2.2 then t.2.1 else p

def fold {α : Type} [DecidableEq α] (f : List (List α)) (t : Pivot α) : List (List α) :=
  (outside f t.1).map (fun r => r.map (identify t))

private theorem ends_forced {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α}
    (valid : Valid f t) {s : Finset α} (cover : Covers f s) (off : t.1 ∉ s) :
    t.2.1 ∈ s ∧ t.2.2 ∈ s := by
  have endpoint (u : α) (existsRow : ∃ r ∈ f, pairRow r t.1 u = true) : u ∈ s := by
    obtain ⟨r, row, pair⟩ := existsRow
    obtain ⟨p, inRow, selected⟩ := cover r row
    rcases (pairRow_exact.mp pair).2.2 p inRow with h | h
    · exact (off (h ▸ selected)).elim
    · exact h ▸ selected
  exact ⟨endpoint _ valid.left, endpoint _ valid.right⟩

theorem project {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α}
    (valid : Valid f t) {s : Finset α} (cover : Covers f s) :
    ∃ next : Finset α, Covers (fold f t) next ∧ next.card + 1 ≤ s.card := by
  classical
  by_cases center : t.1 ∈ s
  · refine ⟨(s.erase t.1).image (identify t), ?_, ?_⟩
    · intro r included
      obtain ⟨old, off, rfl⟩ := List.mem_map.mp included
      obtain ⟨p, used, selected⟩ := cover old (mem_outside.mp off).1
      have ne : p ≠ t.1 := fun h => (mem_outside.mp off).2 (h ▸ used)
      exact ⟨identify t p, List.mem_map_of_mem used,
        Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨ne,selected⟩, rfl⟩⟩
    · have removed := Finset.card_erase_add_one center
      have size := Finset.card_image_le (f := identify t) (s := s.erase t.1)
      omega
  · obtain ⟨keep, drop⟩ := ends_forced valid cover center
    refine ⟨(s.erase t.2.2).image (identify t), ?_, ?_⟩
    · intro r included
      obtain ⟨old, off, rfl⟩ := List.mem_map.mp included
      obtain ⟨p, used, selected⟩ := cover old (mem_outside.mp off).1
      refine ⟨identify t p, List.mem_map_of_mem used, Finset.mem_image.mpr ?_⟩
      by_cases same : p = t.2.2
      · exact ⟨t.2.1, Finset.mem_erase.mpr ⟨valid.ends_ne,keep⟩, by simp [identify,same,valid.ends_ne]⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨same,selected⟩, rfl⟩
    · have removed := Finset.card_erase_add_one drop
      have size := Finset.card_image_le (f := identify t) (s := s.erase t.2.2)
      omega

theorem lift {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α}
    (valid : Valid f t) {s : Finset α} (covered : Covers (fold f t) s) :
    ∃ original : Finset α, Covers f original ∧ original.card ≤ s.card + 1 := by
  let add := if t.2.1 ∈ s then t.2.2 else t.1
  refine ⟨insert add s, ?_, Finset.card_insert_le _ _⟩
  intro r inF
  by_cases on : t.1 ∈ r
  · by_cases high : t.2.1 ∈ s
    · rcases valid.covered r inF on with keep | drop
      · exact ⟨t.2.1, keep, Finset.mem_insert_of_mem high⟩
      · exact ⟨t.2.2, drop, by simp [add,high]⟩
    · exact ⟨t.1, on, by simp [add,high]⟩
  · have remains := mem_outside.mpr ⟨inF,on⟩
    have inFold : r.map (identify t) ∈ fold f t := List.mem_map_of_mem remains
    obtain ⟨p, inR, used⟩ := covered _ inFold
    obtain ⟨q, old, rfl⟩ := List.mem_map.mp inR
    refine ⟨q, old, ?_⟩
    by_cases same : q = t.2.2
    · have high : t.2.1 ∈ s := by simpa [identify,same] using used
      simp [add,high,same]
    · exact Finset.mem_insert_of_mem (by simpa [identify,same] using used)

theorem fold_exact {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α}
    (valid : Valid f t) (budget : Nat) : Within f budget ↔ 1 ≤ budget ∧ Within (fold f t) (budget-1) := by
  constructor
  · rintro ⟨s, covered, cap⟩
    obtain ⟨r, hit, count⟩ := project valid covered
    exact ⟨by omega, r, hit, by omega⟩
  · rintro ⟨paid, s, hit, cap⟩
    obtain ⟨r, covered, count⟩ := lift valid hit
    exact ⟨r, covered, by omega⟩

theorem fold_decreases {α : Type} [DecidableEq α] {f : List (List α)} {t : Pivot α}
    (valid : Valid f t) : (fold f t).length < f.length := by
  obtain ⟨r, used, pair⟩ := valid.left
  have center := (pairRow_exact.mp pair).1
  have subset : (outside f t.1).Sublist f := List.filter_sublist
  have strict : (outside f t.1).length < f.length := by
    by_contra! no
    have eq := subset.eq_of_length (Nat.le_antisymm subset.length_le no)
    have h : r ∈ outside f t.1 := by rwa [eq]
    exact (mem_outside.mp h).2 center
  simpa [fold] using strict

end CanonicalResidual.GuardSupport.Folding

#print axioms CanonicalResidual.GuardSupport.Folding.fold_exact
