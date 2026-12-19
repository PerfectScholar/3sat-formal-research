import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBundleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors

open Merge (Edges Arc Walk connected connected_exact)
open SignedSharing (Form Triple Source)

def opposite (g : Edges) (pins : Nat × Nat) (x y : Nat) : Bool :=
  (connected g pins.1 x && connected g pins.2 y) ||
    (connected g pins.2 x && connected g pins.1 y)

def discharges (g : Edges) (pins : Nat × Nat) (e : Nat × Nat) (t : Triple) : Bool :=
  (e == edge t.1 t.2.1 && (connected g t.2.1 t.2.2 || opposite g pins t.1 t.2.2)) ||
    (e == edge t.1 t.2.2 && (connected g t.2.1 t.2.2 || opposite g pins t.1 t.2.1))

def advance (q : Query) (g : Edges) : Edges :=
  (support q.1).filter fun e => g.contains e || q.1.any (discharges g q.2 e)

def saturated (q : Query) : Edges := (advance q)^[(support q.1).length] []

def Respect (g : Edges) (b : Nat → Bool) : Prop :=
  ∀ e ∈ g,b e.1 = b e.2

theorem path_equal {g : Edges} {b : Nat → Bool} (known : Respect g b) {x y : Nat} (h : Walk g x y) : b x = b y :=
  Merge.walk_eq b (fun x y a => a.elim (known (x,y)) (fun r => (known (y,x) r).symm)) h

theorem opposite_ne {g : Edges} {p : Nat × Nat} {b : Nat → Bool} {x y : Nat}
    (eq : Respect g b) (s : b p.1 = true) (t : b p.2 = false)
    (test : opposite g p x y = true) : b x ≠ b y := by
  simp only [opposite,Bool.or_eq_true,Bool.and_eq_true,connected_exact] at test
  intro bad
  rcases test with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Bool.noConfusion (s.symm.trans ((path_equal eq hx).trans (bad.trans ((path_equal eq hy).symm.trans t))))
  · exact Bool.noConfusion (t.symm.trans ((path_equal eq hx).trans (bad.trans ((path_equal eq hy).symm.trans s))))

private theorem sorted_eq (b : Nat → Bool) {x y : Nat} (eq : b x = b y) : b (edge x y).1 = b (edge x y).2 := by
  rcases Nat.le_total x y with h | h
  · simpa [edge,min_eq_left h,max_eq_right h] using eq
  · simpa [edge,min_eq_right h,max_eq_left h] using eq.symm

theorem discharge_sound {q : Query} {g : Edges} {b : Nat → Bool} {e : Nat × Nat} {t : Triple}
    (known : Respect g b) (model : Source q.1 b) (l : b q.2.1 = true) (r : b q.2.2 = false)
    (used : t ∈ q.1) (fires : discharges g q.2 e t = true) : b e.1 = b e.2 := by
  simp only [discharges,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at fires
  have holds := model t used
  rcases fires with ⟨rfl,sides | denied⟩ | ⟨rfl,sides | denied⟩
  · have eq := path_equal known ((connected_exact ..).mp sides)
    exact sorted_eq b (holds.elim id (fun h => h.trans eq.symm))
  · exact sorted_eq b (holds.resolve_right (opposite_ne known l r denied))
  · have eq := path_equal known ((connected_exact ..).mp sides)
    exact sorted_eq b (holds.elim (fun h => h.trans eq) id)
  · exact sorted_eq b (holds.resolve_left (opposite_ne known l r denied))

theorem advance_sound {q : Query} {g : Edges} {b : Nat → Bool} (known : Respect g b)
    (model : Source q.1 b) (l : b q.2.1 = true) (r : b q.2.2 = false) : Respect (advance q g) b := by
  intro e seen
  have test := (List.mem_filter.mp seen).2
  rw [Bool.or_eq_true] at test
  rcases test with before | now
  · exact known e (List.contains_iff_mem.mp before)
  · obtain ⟨t,used,fires⟩ := List.any_eq_true.mp now
    exact discharge_sound known model l r used fires

theorem saturate_respects {q : Query} {b : Nat → Bool} (model : Source q.1 b)
    (l : b q.2.1 = true) (r : b q.2.2 = false) : Respect (saturated q) b := by
  have all (n : Nat) : Respect ((advance q)^[n] []) b := by
    induction n with
    | zero => intro e used; exact (List.not_mem_nil used).elim
    | succ n ih => rw [Function.iterate_succ_apply']; exact advance_sound ih model l r
  exact all _

def Canonical (q : Query) (g : Edges) : Prop :=
  g = (support q.1).filter g.contains

theorem advance_sublist (q : Query) (g : Edges) : (advance q g).Sublist (support q.1) :=
  List.filter_sublist

theorem canonical_sublist {q : Query} {g : Edges} (shape : Canonical q g) : g.Sublist (support q.1) := by
  conv_lhs => rw [show g = (support q.1).filter g.contains from shape]
  exact List.filter_sublist

theorem advance_canonical (q : Query) (g : Edges) : Canonical q (advance q g) := by
  unfold Canonical
  conv_lhs => unfold advance
  apply List.filter_congr
  intro e used
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  exact ⟨fun h => List.mem_filter.mpr ⟨used,h⟩,fun h => (List.mem_filter.mp h).2⟩

theorem advance_contains {q : Query} {g : Edges} (sub : g ⊆ support q.1) : g ⊆ advance q g := by
  intro e used
  exact List.mem_filter.mpr ⟨sub used,by rw [Bool.or_eq_true,List.contains_iff_mem]; exact .inl used⟩

private theorem eq_of_canonical {q : Query} {a b : Edges} (ha : Canonical q a) (hb : Canonical q b)
    (same : ∀ e,e ∈ a ↔ e ∈ b) : a = b := by
  conv_lhs => rw [show a = (support q.1).filter a.contains from ha]
  conv_rhs => rw [show b = (support q.1).filter b.contains from hb]
  exact List.filter_congr (fun e _ => (Bool.eq_iff_iff.mpr
    (List.contains_iff_mem.trans ((same e).trans List.contains_iff_mem.symm))))

theorem strict_growth {q : Query} {g : Edges} (ha : Canonical q g) (changed : advance q g ≠ g) :
    g.length < (advance q g).length := by
  classical
  have sub := advance_contains (canonical_sublist ha).subset
  have subsets : g.toFinset ⊆ (advance q g).toFinset :=
    fun e he => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp he))
  have ne : g.toFinset ≠ (advance q g).toFinset := by
    intro impossible
    apply changed
    apply eq_of_canonical (advance_canonical ..) ha
    intro e
    rw [← List.mem_toFinset,← List.mem_toFinset,impossible]
  have nd : (support q.1).Nodup := List.nodup_dedup _
  have physical := Finset.card_lt_card (ssubset_of_subset_of_ne subsets ne)
  rwa [List.toFinset_card_of_nodup ((canonical_sublist ha).nodup nd),
    List.toFinset_card_of_nodup ((advance_sublist ..).nodup nd)] at physical

theorem advance_fixed_in (q : Query) (n : Nat) (g : Edges) (shape : Canonical q g)
    (budget : (support q.1).length ≤ g.length + n) :
    advance q ((advance q)^[n] g) = (advance q)^[n] g := by
  induction n generalizing g with
  | zero =>
    change advance q g = g
    by_contra changed
    have grown := strict_growth shape changed
    have maximum := (advance_sublist q g).length_le
    omega
  | succ n ih =>
    by_cases stays : advance q g = g
    · rw [Function.iterate_fixed stays,stays]
    · rw [Function.iterate_succ_apply]
      exact ih _ (advance_canonical ..) (by have up := strict_growth shape stays; omega)

theorem saturated_fixed (q : Query) : advance q (saturated q) = saturated q :=
  advance_fixed_in q _ [] (by simp [Canonical]) (by simp)

theorem connected_rejects {q : Query} (hit : connected (saturated q) q.2.1 q.2.2 = true) : ¬ Pinned q := by
  rintro ⟨b,model,l,r⟩
  have eq := path_equal (saturate_respects model l r) ((connected_exact ..).mp hit)
  exact Bool.noConfusion (l.symm.trans (eq.trans r))

theorem empty_connected (x y : Nat) : connected [] x y = true ↔ x = y := by
  rw [connected_exact]
  constructor
  · intro h
    exact Merge.walk_eq id (fun a b rel => (by simp [Arc] at rel : False).elim) h
  · rintro rfl
    exact .refl

/-- Distinct triples with no row containing both anchors have no first forced edge. -/
theorem advance_empty {q : Query}
    (distinct : ∀ t ∈ q.1,t.2.1 ≠ t.2.2)
    (separate : ∀ t ∈ q.1,
      ¬ (q.2.1 ∈ Pivot.rowNames t ∧ q.2.2 ∈ Pivot.rowNames t)) :
    advance q [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  have h := (List.mem_filter.mp used).2
  simp only [List.contains_nil,Bool.false_or] at h
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp h
  simp only [discharges,opposite,Bool.or_eq_true,Bool.and_eq_true,empty_connected] at h
  rcases h with ⟨_,same | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ | ⟨_,same | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
  · exact distinct t ht same
  · exact separate t ht ⟨by simp [Pivot.rowNames,h₁],by simp [Pivot.rowNames,h₂]⟩
  · exact separate t ht ⟨by simp [Pivot.rowNames,h₂],by simp [Pivot.rowNames,h₁]⟩
  · exact distinct t ht same
  · exact separate t ht ⟨by simp [Pivot.rowNames,h₁],by simp [Pivot.rowNames,h₂]⟩
  · exact separate t ht ⟨by simp [Pivot.rowNames,h₂],by simp [Pivot.rowNames,h₁]⟩

theorem saturated_empty {q : Query} (noSeed : advance q [] = []) : saturated q = [] := by
  unfold saturated
  rw [Function.iterate_fixed noSeed]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors
