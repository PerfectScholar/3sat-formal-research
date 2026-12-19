import AutarkyPrune
import SupportBlindNative
import PvsNPNativeBridge

/-! A star makes every nonempty autarky assign all occurring names.
This is a star variant of the cycle using complementary copies in Proposition 3.3 of
Marek and Truszczyński, *Algorithmic Properties of Autarkies*.
-/
namespace AutarkyWidth

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM
open ComputableInPolyTime

def original (v : Nat) : Nat := 2 * v + 2
def complement (v : Nat) : Nat := 2 * v + 3

private def pair (x y : Nat) : CNF Nat :=
  [[(x, true), (y, true)], [(x, false), (y, false)]]

private def link (x y z : Nat) : CNF Nat :=
  [[(x, true), (y, true), (z, true)], [(x, false), (y, true), (z, true)]]

private def block (v : Nat) : CNF Nat :=
  (pair (original v) (complement v) ++ link (original v) 0 1) ++ link 0 (original v) (complement v)

def saturate (f : CNF Nat) : CNF Nat :=
  (f.relabel original ++ pair 0 1) ++ f.distinctVars.flatMap block

def NonemptyAutarky (f : CNF Nat) : Prop :=
  ∃ assigned : Finset Nat, ∃ value : Nat → Bool,
    assigned ⊆ f.vars.toFinset ∧ assigned.Nonempty ∧ Autarky f assigned value

private theorem pair_member (x y : Nat) (s : Bool) : [(x, s), (y, s)] ∈ pair x y := by
  cases s <;> simp [pair]

private theorem link_member (x y z : Nat) (s : Bool) : [(x, s), (y, true), (z, true)] ∈ link x y z := by
  cases s <;> simp [link]

private theorem pair_closed {f : CNF Nat} {assigned : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f assigned a) {x y : Nat} (rows : pair x y ⊆ f)
    (seed : x ∈ assigned ∨ y ∈ assigned) : x ∈ assigned ∧ y ∈ assigned := by
  rcases seed with left | right
  · refine ⟨left, ?_⟩
    obtain ⟨l, hl, used, sign⟩ := safe _ (rows (pair_member x y (!(a x))))
      ⟨(x, !(a x)), by simp, left⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · cases h : a x <;> simp [h] at sign
    · exact used
  · refine ⟨?_, right⟩
    obtain ⟨l, hl, used, sign⟩ := safe _ (rows (pair_member x y (!(a y))))
      ⟨(y, !(a y)), by simp, right⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact used
    · cases h : a y <;> simp [h] at sign

private theorem link_closed {f : CNF Nat} {assigned : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f assigned a) {x y z : Nat} (rows : link x y z ⊆ f) (seed : x ∈ assigned) :
    y ∈ assigned ∨ z ∈ assigned := by
  obtain ⟨l, hl, used, sign⟩ := safe _ (rows (link_member x y z (!(a x))))
    ⟨(x, !(a x)), by simp, seed⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · cases h : a x <;> simp [h] at sign
  · exact Or.inl used
  · exact Or.inr used

private theorem center_included (f : CNF Nat) : pair 0 1 ⊆ saturate f :=
  fun _ hc => List.mem_append_left _ (List.mem_append_right _ hc)

private theorem block_included (f : CNF Nat) {v : Nat} (used : v ∈ f.vars) : block v ⊆ saturate f := by
  intro c hc
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, CNF.mem_distinctVars.mpr used, hc⟩)

private theorem name_cases (f : CNF Nat) {v : Nat} (used : v ∈ (saturate f).vars) :
    v = 0 ∨ v = 1 ∨ ∃ w ∈ f.vars, v = original w ∨ v = complement w := by
  obtain ⟨c, hc, sign, lit⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hc with head | more
  · rcases List.mem_append.mp head with source | center
    · have named : v ∈ (f.relabel original).vars := CNF.mem_vars.mpr ⟨c, source, sign, lit⟩
      rw [CNF.vars_relabel] at named
      obtain ⟨w, hw, equal⟩ := List.mem_map.mp named
      exact Or.inr (Or.inr ⟨w, hw, Or.inl equal.symm⟩)
    · simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at center
      rcases center with rfl | rfl <;> simp at lit <;> tauto
  · obtain ⟨w, hw, row⟩ := List.mem_flatMap.mp more
    have names : v = 0 ∨ v = 1 ∨ v = original w ∨ v = complement w := by
      simp only [block, pair, link, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at row
      rcases row with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> simp at lit <;> tauto
    rcases names with h0 | h1 | named
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨w, CNF.mem_distinctVars.mp hw, named⟩)

theorem saturate_name_cases (f : CNF Nat) {v : Nat} (used : v ∈ (saturate f).vars) :
    v = 0 ∨ v = 1 ∨ ∃ w ∈ f.vars, v = original w ∨ v = complement w :=
  name_cases f used

theorem saturate_center_row (f : CNF Nat) (s : Bool) :
    [(0, s), (1, s)] ∈ saturate f := center_included f (pair_member 0 1 s)

theorem saturate_pair_row (f : CNF Nat) {v : Nat} (used : v ∈ f.vars) (s : Bool) :
    [(original v, s), (complement v, s)] ∈ saturate f :=
  block_included f used (List.mem_append_left _ (List.mem_append_left _ (pair_member _ _ s)))

theorem saturate_to_center_row (f : CNF Nat) {v : Nat} (used : v ∈ f.vars) (s : Bool) :
    [(original v, s), (0, true), (1, true)] ∈ saturate f :=
  block_included f used (List.mem_append_left _ (List.mem_append_right _ (link_member _ _ _ s)))

theorem saturate_from_center_row (f : CNF Nat) {v : Nat} (used : v ∈ f.vars) (s : Bool) :
    [(0, s), (original v, true), (complement v, true)] ∈ saturate f :=
  block_included f used (List.mem_append_right _ (link_member _ _ _ s))

theorem saturate_input_row (f : CNF Nat) {c : Clause Nat} (member : c ∈ f) :
    c.relabel original ∈ saturate f :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, member, rfl⟩))

theorem saturate_row_cases (f : CNF Nat) {c : Clause Nat} (member : c ∈ saturate f) :
    (∃ r ∈ f, c = r.relabel original) ∨ (∃ s : Bool, c = [(0, s), (1, s)]) ∨
      ∃ v ∈ f.vars, ∃ s : Bool,
        c = [(original v, s), (complement v, s)] ∨
          c = [(original v, s), (0, true), (1, true)] ∨
          c = [(0, s), (original v, true), (complement v, true)] := by
  simp only [saturate, CNF.relabel, List.mem_append, List.mem_map, List.mem_flatMap] at member
  rcases member with (⟨r, hr, same⟩ | center) | ⟨v, hv, row⟩
  · exact Or.inl ⟨r, hr, same.symm⟩
  · simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at center
    exact Or.inr (Or.inl (center.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)))
  · refine Or.inr (Or.inr ⟨v, CNF.mem_distinctVars.mp hv, ?_⟩)
    simp only [block, pair, link, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with ((h | h) | (h | h)) | (h | h)
    · exact ⟨true, Or.inl h⟩
    · exact ⟨false, Or.inl h⟩
    · exact ⟨true, Or.inr (Or.inl h)⟩
    · exact ⟨false, Or.inr (Or.inl h)⟩
    · exact ⟨true, Or.inr (Or.inr h)⟩
    · exact ⟨false, Or.inr (Or.inr h)⟩

theorem saturate_center_occurs (f : CNF Nat) : 0 ∈ (saturate f).vars :=
  CNF.mem_vars.mpr ⟨_, center_included f (pair_member 0 1 true), true, by simp⟩

theorem saturate_autarky_total (f : CNF Nat) {assigned : Finset Nat} {a : Nat → Bool}
    (subset : assigned ⊆ (saturate f).vars.toFinset) (nonempty : assigned.Nonempty)
    (safe : Autarky (saturate f) assigned a) : assigned = (saturate f).vars.toFinset := by
  have mates (v : Nat) (used : v ∈ f.vars) : pair (original v) (complement v) ⊆ saturate f :=
    fun _ row => block_included f used (List.mem_append_left _ (List.mem_append_left _ row))
  have toCenter (v : Nat) (used : v ∈ f.vars) : link (original v) 0 1 ⊆ saturate f :=
    fun _ row => block_included f used (List.mem_append_left _ (List.mem_append_right _ row))
  have fromCenter (v : Nat) (used : v ∈ f.vars) : link 0 (original v) (complement v) ⊆ saturate f :=
    fun _ row => block_included f used (List.mem_append_right _ row)
  obtain ⟨seed, used⟩ := nonempty
  have centerAssigned : (0 : Nat) ∈ assigned ∧ (1 : Nat) ∈ assigned := by
    apply pair_closed safe (center_included f)
    rcases name_cases f (List.mem_toFinset.mp (subset used)) with zero | one | ⟨v, hv, his⟩
    · exact Or.inl (zero ▸ used)
    · exact Or.inr (one ▸ used)
    · have active : original v ∈ assigned ∨ complement v ∈ assigned := by
        rcases his with same | same
        · exact Or.inl (same ▸ used)
        · exact Or.inr (same ▸ used)
      exact link_closed safe (toCenter v hv) (pair_closed safe (mates v hv) active).1
  apply Finset.Subset.antisymm subset
  intro v present
  rcases name_cases f (List.mem_toFinset.mp present) with zero | one | ⟨w, hw, his⟩
  · exact zero.symm ▸ centerAssigned.1
  · exact one.symm ▸ centerAssigned.2
  · have both := pair_closed safe (mates w hw) (link_closed safe (fromCenter w hw) centerAssigned.1)
    rcases his with same | same
    · exact same.symm ▸ both.1
    · exact same.symm ▸ both.2

def extend (a : Nat → Bool) (center : Bool) (v : Nat) : Bool :=
  let w := v / 2
  let value := if w = 0 then center else a (w - 1)
  if v % 2 = 0 then value else !value

@[simp] theorem extend_center (a : Nat → Bool) (center : Bool) : extend a center 0 = center := rfl

@[simp] theorem extend_center_mate (a : Nat → Bool) (center : Bool) : extend a center 1 = !center := rfl

@[simp] theorem extend_original (a : Nat → Bool) (center : Bool) (v : Nat) :
    extend a center (original v) = a v := by
  have div : original v / 2 = v + 1 := by unfold original; omega
  have mod : original v % 2 = 0 := by unfold original; omega
  simp [extend, div, mod]

@[simp] theorem extend_complement (a : Nat → Bool) (center : Bool) (v : Nat) :
    extend a center (complement v) = !(a v) := by
  have div : complement v / 2 = v + 1 := by unfold complement; omega
  have mod : complement v % 2 = 1 := by unfold complement; omega
  simp [extend, div, mod]

private theorem pair_eval (a : Nat → Bool) {x y : Nat} (opposite : a y = !(a x)) :
    (pair x y).eval a = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hc
  apply (Clause.eval_eq_true_iff _ _).mpr
  rcases hc with rfl | rfl <;> cases hx : a x
  · exact ⟨(y, true), by simp, by simp [opposite, hx]⟩
  · exact ⟨(x, true), by simp, hx⟩
  · exact ⟨(x, false), by simp, hx⟩
  · exact ⟨(y, false), by simp, by simp [opposite, hx]⟩

private theorem link_eval (a : Nat → Bool) {x y z : Nat} (opposite : a z = !(a y)) :
    (link x y z).eval a = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  simp only [link, List.mem_cons, List.not_mem_nil, or_false] at hc
  apply (Clause.eval_eq_true_iff _ _).mpr
  rcases hc with rfl | rfl <;> cases hy : a y
  · exact ⟨(z, true), by simp, by simp [opposite, hy]⟩
  · exact ⟨(y, true), by simp, hy⟩
  · exact ⟨(z, true), by simp, by simp [opposite, hy]⟩
  · exact ⟨(y, true), by simp, hy⟩

theorem saturate_lift (f : CNF Nat) (a : Nat → Bool) (center : Bool) (model : f.eval a = true) :
    (saturate f).eval (extend a center) = true := by
  let e := extend a center
  have source : (f.relabel original).eval e = true := by
    rw [CNF.eval_relabel]
    have same : e ∘ original = a := by funext v; simp [e]
    simpa only [same] using model
  have hub : (pair 0 1).eval e = true := pair_eval e (by simp [e])
  have extra : CNF.eval e (f.distinctVars.flatMap block) = true := by
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro c hc
    obtain ⟨v, _, row⟩ := List.mem_flatMap.mp hc
    have works : (block v).eval e = true := by
      simp only [block, CNF.eval_append, Bool.and_eq_true]
      exact ⟨⟨pair_eval e (by simp [e]), link_eval e (by simp [e])⟩, link_eval e (by simp [e])⟩
    exact (CNF.eval_eq_true_iff _ _).mp works c row
  simp only [saturate, CNF.eval_append, Bool.and_eq_true]
  exact ⟨⟨source, hub⟩, extra⟩

theorem saturate_project (f : CNF Nat) (a : Nat → Bool)
    (model : (saturate f).eval a = true) : f.eval (a ∘ original) = true := by
  simp only [saturate, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at model
  exact model.1.1

theorem model_autarky (f : CNF Nat) (a : Nat → Bool) (model : f.eval a = true) :
    Autarky f f.vars.toFinset a := by
  intro c hc _
  obtain ⟨l, hl, value⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp model c hc)
  exact ⟨l, hl, List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩), value⟩

theorem autarky_project (f : CNF Nat) (nonemptyRows : ∀ c ∈ f, c ≠ []) {assigned : Finset Nat}
    {a : Nat → Bool} (subset : assigned ⊆ (saturate f).vars.toFinset) (someName : assigned.Nonempty)
    (safe : Autarky (saturate f) assigned a) : f.eval (a ∘ original) = true := by
  have full := saturate_autarky_total f subset someName safe
  rw [← CNF.eval_relabel]
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  have present : c ∈ saturate f := List.mem_append_left _ (List.mem_append_left _ hc)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  cases d with
  | nil => exact (nonemptyRows [] hd rfl).elim
  | cons l rest =>
    have seen : (original l.1, l.2) ∈ Clause.relabel original (l :: rest) :=
      List.mem_map.mpr ⟨l, by simp, rfl⟩
    have used := List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, present, l.2, seen⟩)
    obtain ⟨w, hw, _, good⟩ := safe _ present ⟨(original l.1, l.2), seen, full.symm ▸ used⟩
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨w, hw, good⟩

theorem saturate_exists_iff (f : CNF Nat) (nonemptyRows : ∀ c ∈ f, c ≠ []) :
    NonemptyAutarky (saturate f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨assigned, a, subset, someName, safe⟩
    exact ⟨a ∘ original, autarky_project f nonemptyRows subset someName safe⟩
  · rintro ⟨a, model⟩
    exact ⟨(saturate f).vars.toFinset, extend a false, fun _ h => h,
      ⟨0, List.mem_toFinset.mpr (saturate_center_occurs f)⟩,
      model_autarky _ _ (saturate_lift f a false model)⟩

theorem saturate_size (f : CNF Nat) : (saturate f).length = f.length + 2 + 6 * f.numVars := by
  have rows (names : List Nat) : (names.flatMap block).length = 6 * names.length := by
    induction names with
    | nil => simp
    | cons v rest ih =>
      simp [block, pair, link, ih, Nat.mul_succ, Nat.add_comm]
      omega
  simp [saturate, CNF.relabel, pair, rows, CNF.length_distinctVars]
  omega

theorem saturate_width (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    ∀ c ∈ saturate f, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with head | more
  · rcases List.mem_append.mp head with source | center
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp source
      simpa [Clause.relabel] using width d hd
    · simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at center
      rcases center with rfl | rfl <;> decide
  · obtain ⟨v, _, row⟩ := List.mem_flatMap.mp more
    simp only [block, pair, link, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> simp

private abbrev encCl := encList (encPair encNat encBool)

theorem original_poly : ComputableInPolyTime original encNat encNat := by
  unfold original
  fun_prop

theorem complement_poly : ComputableInPolyTime complement encNat encNat := by
  unfold complement
  fun_prop

private theorem pair_poly : ComputableInPolyTime (fun p : Nat × Nat => pair p.1 p.2)
    (encPair encNat encNat) encCNF := by
  unfold pair
  fun_prop

private theorem link_poly : ComputableInPolyTime (fun p : Nat × (Nat × Nat) => link p.1 p.2.1 p.2.2)
    (encPair encNat (encPair encNat encNat)) encCNF := by
  unfold link
  fun_prop

private theorem block_poly : ComputableInPolyTime block encNat encCNF := by
  have names := original_poly.prod complement_poly
  have mates := pair_poly.comp names
  have toCenter := link_poly.comp (original_poly.prod (const (0, 1)))
  have fromCenter := link_poly.comp ((const 0).prod names)
  exact listAppend' (listAppend' mates toCenter) fromCenter

theorem saturate_poly : ComputableInPolyTime saturate encCNF encCNF := by
  have blocks : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.flatMap block) encCNF encCNF := by
    have names : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars) encCNF (encList encNat) :=
      CNF.computableInPolyTime_distinctVars encNat
    have program := (flatten encCl).comp ((map block_poly).comp names)
    change ComputableInPolyTime _ encCNF (encList encCl)
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using program
  exact listAppend' (listAppend' (CNF.computableInPolyTime_relabel original_poly) (const (pair 0 1))) blocks

theorem normalized_sat (f : CNF Nat) : (SupportBlindReduction.reduceThreeSAT f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun sat => ⟨SupportBlindReduction.reduceThreeSAT_shape f, sat⟩, fun h => h.2⟩

def saturateThreeSAT (f : CNF Nat) := saturate (SupportBlindReduction.reduceThreeSAT f)

def ThreeAutarky : Set (CNF Nat) := {f | (∀ c ∈ f, c.length ≤ 3) ∧ NonemptyAutarky f}

theorem saturateThreeSAT_poly : ComputableInPolyTime saturateThreeSAT encCNF encCNF :=
  saturate_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem saturateThreeSAT_correct (f : CNF Nat) : saturateThreeSAT f ∈ ThreeAutarky ↔ f ∈ ThreeSAT := by
  let source := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have width := saturate_width source (fun c hc => (shape.1 c hc).1.le)
  have nonempty (c : Clause Nat) (hc : c ∈ source) : c ≠ [] := by
    rintro rfl
    have bad := (shape.1 _ hc).1
    simp at bad
  change ((∀ c ∈ saturate source, c.length ≤ 3) ∧ NonemptyAutarky (saturate source)) ↔ _
  exact (and_iff_right width).trans ((saturate_exists_iff source nonempty).trans (normalized_sat f))

theorem threeAutarky_npHard : NPHard encCNF ThreeAutarky :=
  ThreeSAT_npHard.trans ⟨saturateThreeSAT, saturateThreeSAT_poly, fun f => (saturateThreeSAT_correct f).symm⟩

end AutarkyWidth

#print axioms AutarkyWidth.saturate_autarky_total
#print axioms AutarkyWidth.saturate_exists_iff
#print axioms AutarkyWidth.threeAutarky_npHard
