import ResidualGuardSupportNative

namespace CanonicalResidual.GuardSupport.Packing

abbrev Pick (α : Type) := List α × α

def overlaps {α : Type} [DecidableEq α] (r s : List α) : Bool :=
  r.any (fun x => decide (x ∈ s))

theorem overlaps_iff {α : Type} [DecidableEq α] (r s : List α) :
    overlaps r s = true ↔ ∃ x ∈ r, x ∈ s := by
  simp [overlaps, List.any_eq_true]

def touches {α : Type} [DecidableEq α] (ps : List (Pick α)) (r : List α) : Bool :=
  ps.any (fun p => overlaps p.1 r)

def hits {α : Type} [DecidableEq α] (ps : List (Pick α)) (r : List α) : Bool :=
  ps.any (fun p => decide (p.2 ∈ r))

def clears {α : Type} [DecidableEq α] (f : List (List α)) (ps : List (Pick α)) : Bool :=
  f.all (fun r => !touches ps r || hits ps r)

def remaining {α : Type} [DecidableEq α] (f : List (List α)) (ps : List (Pick α)) : List (List α) :=
  f.filter (fun r => !touches ps r)

theorem mem_remaining {α : Type} [DecidableEq α] {f : List (List α)} {ps : List (Pick α)} {r : List α} :
    r ∈ remaining f ps ↔ r ∈ f ∧ touches ps r = false := by
  simp [remaining]

def DisjointRows (r s : List α) : Prop := ∀ x ∈ r, x ∉ s

structure Valid {α : Type} [DecidableEq α] (f : List (List α)) (ps : List (Pick α)) : Prop where
  nonempty : ps ≠ []
  inFormula : ∀ q ∈ ps, q.1 ∈ f ∧ q.2 ∈ q.1
  apart : ps.Pairwise (fun q r => DisjointRows q.1 r.1)
  clearsAll : clears f ps = true

def choices (f : List (List α)) : List (Pick α) := f.flatMap (fun r => r.map (fun x => (r, x)))

theorem mem_choices {f : List (List α)} {p : Pick α} : p ∈ choices f ↔ p.1 ∈ f ∧ p.2 ∈ p.1 := by
  rcases p with ⟨r, x⟩
  simp [choices, List.mem_flatMap, List.mem_map, Prod.ext_iff]

def orderedPairs (ps : List (Pick α)) : List (Pick α × Pick α) :=
  ps.flatMap (fun p => ps.map (fun q => (p, q)))

theorem mem_orderedPairs {ps : List (Pick α)} {p q : Pick α} :
    (p, q) ∈ orderedPairs ps ↔ p ∈ ps ∧ q ∈ ps := by
  simp [orderedPairs, List.mem_flatMap, List.mem_map, Prod.ext_iff]

def chooseOne {α : Type} [DecidableEq α] (f : List (List α)) : Option (Pick α) :=
  (choices f).find? (fun p => clears f [p])

def pairOK {α : Type} [DecidableEq α] (f : List (List α)) (ps : Pick α × Pick α) : Bool :=
  !overlaps ps.1.1 ps.2.1 && clears f [ps.1, ps.2]

def chooseTwo {α : Type} [DecidableEq α] (f : List (List α)) : Option (Pick α × Pick α) :=
  (orderedPairs (choices f)).find? (pairOK f)

def choose {α : Type} [DecidableEq α] (f : List (List α)) : Option (List (Pick α)) :=
  match chooseOne f with
  | some p => some [p]
  | none => (chooseTwo f).map (fun (p,q) => [p,q])

theorem choose_valid {α : Type} [DecidableEq α] {f : List (List α)} {ps : List (Pick α)}
    (h : choose f = some ps) : Valid f ps := by
  unfold choose at h
  cases one : chooseOne f with
  | some p =>
    simp only [one, Option.some.injEq] at h
    subst ps
    have inF := mem_choices.mp (List.mem_of_find?_eq_some one)
    have tested : (choices f).find? (fun q => clears f [q]) = some p := one
    have clear := List.find?_some (p := fun q : Pick α => clears f [q]) tested
    exact ⟨by simp, fun q mem => (List.mem_singleton.mp mem).symm ▸ inF,
      by simp, clear⟩
  | none =>
    cases two : chooseTwo f with
    | none => simp [one, two] at h
    | some pq =>
      obtain ⟨p,q⟩ := pq
      simp only [one, two, Option.map_some, Option.some.injEq] at h
      subst ps
      obtain ⟨hp,hq⟩ := mem_orderedPairs.mp (List.mem_of_find?_eq_some two)
      obtain ⟨apart,clear⟩ := Bool.and_eq_true_iff.mp (List.find?_some two : pairOK f (p,q) = true)
      refine ⟨by simp, ?_, ?_, clear⟩
      · intro item used
        rcases List.mem_cons.mp used with rfl | tailUsed
        · exact mem_choices.mp hp
        · obtain rfl := List.mem_singleton.mp tailUsed
          exact mem_choices.mp hq
      · simp [List.pairwise_cons]
        intro x left right
        have hit := (overlaps_iff p.1 q.1).mpr ⟨x,left,right⟩
        simp [hit] at apart

theorem no_small_batch {α : Type} [DecidableEq α] {f : List (List α)} (missing : choose f = none)
    {ps : List (Pick α)} (valid : Valid f ps) : 2 < ps.length := by
  have one : chooseOne f = none := by
    cases check : chooseOne f with
    | none => rfl
    | some _ => simp [choose, check] at missing
  have two : chooseTwo f = none := by
    cases check : chooseTwo f with
    | none => rfl
    | some _ => simp [choose, one, check] at missing
  cases ps with
  | nil => exact (valid.nonempty rfl).elim
  | cons p rest =>
    have pc := mem_choices.mpr (valid.inFormula p List.mem_cons_self)
    cases rest with
    | nil => exact ((List.find?_eq_none.mp one) p pc valid.clearsAll).elim
    | cons q tail =>
      cases tail with
      | nil =>
        have qc := mem_choices.mpr (valid.inFormula q (by simp))
        have apart : !overlaps p.1 q.1 = true := by
          have h := (List.pairwise_cons.mp valid.apart).1 q (by simp)
          cases check : overlaps p.1 q.1 with
          | false => rfl
          | true =>
            obtain ⟨x, left, right⟩ := (overlaps_iff ..).mp check
            exact (h x left right).elim
        have accepted : pairOK f (p,q) = true := Bool.and_eq_true_iff.mpr ⟨apart, valid.clearsAll⟩
        exact ((List.find?_eq_none.mp two) (p,q) (mem_orderedPairs.mpr ⟨pc,qc⟩) accepted).elim
      | cons r tail => simp

private theorem apart_from_untouched {α : Type} [DecidableEq α] {ps : List (Pick α)}
    {r : List α} (untouched : touches ps r = false) {q : Pick α} (hq : q ∈ ps) : DisjointRows q.1 r := by
  intro x hx hr
  have hit : touches ps r = true := List.any_eq_true.mpr ⟨q, hq, (overlaps_iff ..).mpr ⟨x,hx,hr⟩⟩
  simp [untouched] at hit

private theorem pays_disjoint {α : Type} [DecidableEq α] {ps : List (Pick α)}
    {f : List (List α)} {s : Finset α} (apart : ps.Pairwise (fun q r => DisjointRows q.1 r.1))
    (out : ∀ r ∈ f, touches ps r = false) (yes : Covers (ps.map Prod.fst ++ f) s) :
    ∃ t : Finset α, Covers f t ∧ t.card + ps.length ≤ s.card := by
  induction ps generalizing s with
  | nil => exact ⟨s, yes, by simp⟩
  | cons q qs ih =>
    obtain ⟨all, tail⟩ := List.pairwise_cons.mp apart
    obtain ⟨p, selected, marked⟩ := yes q.1 (by simp)
    have after : Covers (qs.map Prod.fst ++ f) (s.erase p) := by
      intro r used
      have original : r ∈ (q :: qs).map Prod.fst ++ f := List.mem_cons_of_mem _ used
      obtain ⟨x, inR, inS⟩ := yes r original
      have notP : p ∉ r := by
        rcases List.mem_append.mp used with among | left
        · obtain ⟨earlier, inTail, rfl⟩ := List.mem_map.mp among
          exact all _ inTail p selected
        · exact apart_from_untouched (out _ left) List.mem_cons_self p selected
      exact ⟨x, inR, Finset.mem_erase.mpr ⟨fun h => notP (h ▸ inR), inS⟩⟩
    have outTail (r : List α) (used : r ∈ f) : touches qs r = false := by
      have full := out r used
      simp only [touches, List.any_cons, Bool.or_eq_false_iff] at full
      exact full.2
    obtain ⟨t, ok, small⟩ := ih tail outTail after
    have count := Finset.card_erase_add_one marked
    refine ⟨t, ok, ?_⟩
    simp only [List.length_cons]
    omega

def Within {α : Type} (f : List (List α)) (budget : Nat) : Prop :=
  ∃ s : Finset α, Covers f s ∧ s.card ≤ budget

theorem remove_exact {α : Type} [DecidableEq α] {f : List (List α)} {ps : List (Pick α)}
    (ok : Valid f ps) (budget : Nat) :
    Within f budget ↔ ps.length ≤ budget ∧ Within (remaining f ps) (budget - ps.length) := by
  constructor
  · rintro ⟨s, hit, cap⟩
    have both : Covers (ps.map Prod.fst ++ remaining f ps) s := by
      intro r used
      apply hit r
      rcases List.mem_append.mp used with anchor | left
      · obtain ⟨q, listed, rfl⟩ := List.mem_map.mp anchor
        exact (ok.inFormula _ listed).1
      · exact (mem_remaining.mp left).1
    obtain ⟨t, cover, size⟩ := pays_disjoint ok.apart (fun _ h => (mem_remaining.mp h).2) both
    exact ⟨by omega, t, cover, by omega⟩
  · rintro ⟨afford, t, hit, cap⟩
    refine ⟨t ∪ (ps.map Prod.snd).toFinset, ?_, ?_⟩
    · intro r used
      cases u : touches ps r with
      | false =>
        obtain ⟨p, found, marked⟩ := hit r (mem_remaining.mpr ⟨used,u⟩)
        exact ⟨p, found, Finset.mem_union.mpr (.inl marked)⟩
      | true =>
        have check := List.all_eq_true.mp ok.clearsAll r used
        have covered : hits ps r = true := by simpa [u] using check
        obtain ⟨p, used, inside⟩ := List.any_eq_true.mp covered
        exact ⟨p.2, of_decide_eq_true inside,
          Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr (List.mem_map_of_mem used)))⟩
    · have h := Finset.card_union_le t (ps.map Prod.snd).toFinset
      have bounded : (ps.map Prod.snd).toFinset.card ≤ ps.length := by
        simpa only [List.length_map] using List.toFinset_card_le (ps.map Prod.snd)
      omega

theorem remaining_decreases {α : Type} [DecidableEq α] {f : List (List α)} {ps : List (Pick α)}
    (ok : Valid f ps) : (remaining f ps).length < f.length := by
  cases ps with
  | nil => exact (ok.nonempty rfl).elim
  | cons p tail =>
    have row := ok.inFormula p List.mem_cons_self
    have touched : touches (p :: tail) p.1 = true :=
      List.any_eq_true.mpr ⟨p, List.mem_cons_self, (overlaps_iff ..).mpr ⟨p.2,row.2,row.2⟩⟩
    have missing : p.1 ∉ remaining f (p :: tail) := by simp [mem_remaining, touched]
    have sub : (remaining f (p :: tail)).Sublist f := List.filter_sublist
    by_contra noDrop
    have same := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt noDrop))
    exact missing (by rw [same]; exact row.1)

end CanonicalResidual.GuardSupport.Packing

#print axioms CanonicalResidual.GuardSupport.Packing.remove_exact
