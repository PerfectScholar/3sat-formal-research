import ResidualAffineBoundarySyndromeGuardPathChoiceColourInterfaceArity

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph ShortCycleFree adjacent adjacent_symm)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4450

def independentPins (g : Graph) (u v : Nat) (p : List Pin) : Prop :=
  (∀ x ∈ p,x.1 ∈ g.1 ∧ x.1 ≠ u ∧ x.1 ≠ v) ∧
  ∀ x ∈ p,∀ y ∈ p,(x.1 = y.1 → x = y) ∧ adjacent g x.1 y.1 = false

private theorem independent_subset {g : Graph} {u v : Nat} {p q : List Pin}
    (sub : q ⊆ p) (good : independentPins g u v p) : independentPins g u v q :=
  ⟨fun x hx => good.1 x (sub hx),fun x hx y hy => good.2 x (sub hx) y (sub hy)⟩

private def paint {g : Graph} {a b : Site} (t : Tripod g a b) (c : Color) : Pin :=
  ((t.site c).1,c)

private theorem paint_injective {g : Graph} {a b : Site} (t : Tripod g a b) :
    Function.Injective (paint t) := fun _ _ h => congrArg Prod.snd h

private theorem paint_present {g : Graph} {a b : Site} (t : Tripod g a b) (c : Color) :
    (paint t c).1 ∈ g.1 ∧ (paint t c).1 ≠ a.1 ∧ (paint t c).1 ≠ b.1 :=
  ⟨site_name (t.present c),t.separate c⟩

private theorem independent_side {g : Graph} (free : ShortCycleFree g) {a b : Site}
    (t : Tripod g a b) (c d : Color) :
    adjacent g (paint t c).1 (paint t d).1 = false :=
  Bool.eq_false_iff.mpr (fun near => free.noTriangle (t.link c) near
    ((adjacent_symm _ _ _).trans (t.link d)))

private theorem missing_pin {p q : List Pin} (unique : p.Nodup) (short : q.length < p.length) :
    ∃ x ∈ p,x ∉ q := by
  classical
  by_contra no
  have subset : p ⊆ q := fun _ hx => by_contra fun hy => no ⟨_,hx,hy⟩
  exact (Nat.not_le_of_lt short) (unique.length_le_of_subset subset)

theorem nonadjacent_sharp {g : Graph} (free : ShortCycleFree g) (min : Dense g) {a b : Site}
    (ha : a ∈ sites g) (away : adjacent g a.1 b.1 = false) :
    ∃ p : List Pin,p.length = 3 ∧ independentPins g a.1 b.1 p ∧ ¬ extendible g a.1 b.1 p ∧
      ∀ q : List Pin,q ⊆ p → q.length < 3 → extendible g a.1 b.1 q := by
  obtain ⟨t⟩ := tripod min ha b
  let p := (List.finRange 3).map (paint t)
  have size : p.length = 3 := by simp [p]
  have uniq : p.Nodup := (List.nodup_finRange 3).map (paint_injective t)
  refine ⟨p,size,⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    exact paint_present t c
  · intro x hx y hy
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨fun eq => congrArg (paint t) (t.distinct eq),independent_side free t c d⟩
  · apply no_extension_iff.mpr
    exact Or.inl (fun c => blocked_iff.mpr ⟨paint t c,List.mem_map_of_mem (List.mem_finRange c),t.link c,rfl⟩)
  · intro q sub smaller
    obtain ⟨x,hx,absent⟩ := missing_pin uniq (smaller.trans_eq size.symm)
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    have noColour (z : Nat) : openAt g q z c = true := by
      apply open_iff.mpr
      intro y hy
      right
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp (sub hy)
      intro eq
      have same : d = c := eq
      exact absent (same ▸ hy)
    exact ⟨c,c,noColour a.1,noColour b.1,Or.inl away⟩

private theorem far_side {g : Graph} (free : ShortCycleFree g) {a b : Site}
    (edge : adjacent g a.1 b.1 = true) (t : Tripod g a b) (c : Color) :
    adjacent g b.1 (paint t c).1 = false :=
  Bool.eq_false_iff.mpr (fun near =>
    free.noTriangle edge near ((adjacent_symm _ _ _).trans (t.link c)))

private theorem opposite_distinct {g : Graph} (free : ShortCycleFree g) {a b : Site}
    (edge : adjacent g a.1 b.1 = true) (l : Tripod g a b) (r : Tripod g b a) (c d : Color) :
    (paint l c).1 ≠ (paint r d).1 := by
  intro same
  exact Bool.noConfusion ((far_side free edge l c).symm.trans (same ▸ r.link d))

private theorem independent_cross {g : Graph} (free : ShortCycleFree g) {a b : Site}
    (edge : adjacent g a.1 b.1 = true) (l : Tripod g a b) (r : Tripod g b a) (c d : Color) :
    adjacent g (paint l c).1 (paint r d).1 = false :=
  Bool.eq_false_iff.mpr (fun near => free.noSquare
    (r.separate d).2.symm (l.separate c).2.symm edge (r.link d)
    ((adjacent_symm _ _ _).trans near) ((adjacent_symm _ _ _).trans (l.link c)))

private theorem missing_on_side {g : Graph} (free : ShortCycleFree g) {a b : Site}
    (reverse : adjacent g b.1 a.1 = true) (l : Tripod g a b) (r : Tripod g b a)
    {q : List Pin} (provenance : ∀ x ∈ q,(∃ c : Color,x = paint l c) ∨ (∃ c : Color,x = paint r c))
    {c : Color} (absent : paint l c ∉ q) :
    openAt g q a.1 c = true := by
  apply open_iff.mpr
  intro x hx
  rcases provenance x hx with ⟨d,rfl⟩ | ⟨d,rfl⟩
  · exact Or.inr (fun eq => absent ((show d = c from eq) ▸ hx))
  · exact Or.inl (far_side free reverse r d)

theorem adjacent_sharp {g : Graph} (free : ShortCycleFree g) (min : Dense g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) (edge : adjacent g a.1 b.1 = true) :
    ∃ p : List Pin,p.length = 4 ∧ independentPins g a.1 b.1 p ∧ ¬ extendible g a.1 b.1 p ∧
      ∀ q : List Pin,q ⊆ p → q.length < 4 → extendible g a.1 b.1 q := by
  obtain ⟨l⟩ := tripod min ha b
  obtain ⟨r⟩ := tripod min hb a
  let p := (others 2).map (paint l) ++ (others 2).map (paint r)
  have back : adjacent g b.1 a.1 = true := (adjacent_symm _ _ _).trans edge
  have size : p.length = 4 := by simp [p,others_length]
  have side {x : Pin} (hx : x ∈ p) :
      (∃ c : Color,c ≠ 2 ∧ x = paint l c) ∨ (∃ c : Color,c ≠ 2 ∧ x = paint r c) := by
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨c,mem_others.mp hc,rfl⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨c,mem_others.mp hc,rfl⟩
  have uniq : p.Nodup := by
    have colors : (others 2).Nodup := (List.nodup_finRange 3).filter _
    refine List.nodup_append.mpr ⟨colors.map (paint_injective l),colors.map (paint_injective r),?_⟩
    intro x hl y hr eq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
    exact opposite_distinct free edge l r c d (congrArg Prod.fst eq)
  refine ⟨p,size,⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    rcases side hx with ⟨c,_,rfl⟩ | ⟨c,_,rfl⟩
    · exact paint_present l c
    · obtain ⟨mem,hb',ha'⟩ := paint_present r c
      exact ⟨mem,ha',hb'⟩
  · intro x hx y hy
    rcases side hx with ⟨c,_,rfl⟩ | ⟨c,_,rfl⟩ <;>
      rcases side hy with ⟨d,_,rfl⟩ | ⟨d,_,rfl⟩
    · exact ⟨fun eq => congrArg (paint l) (l.distinct eq),independent_side free l c d⟩
    · exact ⟨fun eq => (opposite_distinct free edge l r c d eq).elim,independent_cross free edge l r c d⟩
    · exact ⟨fun eq => (opposite_distinct free back r l c d eq).elim,independent_cross free back r l c d⟩
    · exact ⟨fun eq => congrArg (paint r) (r.distinct eq),independent_side free r c d⟩
  · apply no_extension_iff.mpr
    refine Or.inr (Or.inr ⟨edge,2,fun c ne => ?_⟩)
    have showUp (t : Tripod g a b) : paint t c ∈ (others 2).map (paint t) :=
      List.mem_map_of_mem (mem_others.mpr ne)
    exact ⟨blocked_iff.mpr ⟨paint l c,List.mem_append_left _ (showUp l),l.link c,rfl⟩,
      blocked_iff.mpr ⟨paint r c,List.mem_append_right _ (List.mem_map_of_mem (mem_others.mpr ne)),r.link c,rfl⟩⟩
  · intro q sub shorter
    obtain ⟨x,hx,no⟩ := missing_pin uniq (shorter.trans_eq size.symm)
    have prov (y : Pin) (hy : y ∈ q) : (∃ c : Color,y = paint l c) ∨ (∃ c : Color,y = paint r c) :=
      (side (sub hy)).imp (fun ⟨c,_,eq⟩ => ⟨c,eq⟩) (fun ⟨c,_,eq⟩ => ⟨c,eq⟩)
    have stayL : paint l 2 ∉ q := by
      intro used
      rcases side (sub used) with ⟨c,hc,eq⟩ | ⟨c,_,eq⟩
      · exact hc ((paint_injective l eq).symm)
      · exact opposite_distinct free edge l r 2 c (congrArg Prod.fst eq)
    have stayR : paint r 2 ∉ q := by
      intro used
      rcases side (sub used) with ⟨c,_,eq⟩ | ⟨c,hc,eq⟩
      · exact opposite_distinct free back r l 2 c (congrArg Prod.fst eq)
      · exact hc ((paint_injective r eq).symm)
    have prov' (y : Pin) (hy : y ∈ q) := (prov y hy).symm
    rcases side hx with ⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩
    · exact ⟨c,2,missing_on_side free back l r prov no,missing_on_side free edge r l prov' stayR,Or.inr hc⟩
    · exact ⟨2,c,missing_on_side free back l r prov stayL,missing_on_side free edge r l prov' no,Or.inr hc.symm⟩

theorem no_smaller_denials {g : Graph} (free : ShortCycleFree g) (min : Dense g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) (denied : List Pin → Prop)
    (arity : ∀ p,denied p → p.length < (if adjacent g a.1 b.1 then 4 else 3))
    (exactly : ∀ p,independentPins g a.1 b.1 p →
      (extendible g a.1 b.1 p ↔ ¬ ∃ q : List Pin,q ⊆ p ∧ denied q)) : False := by
  classical
  suffices ∃ p : List Pin,independentPins g a.1 b.1 p ∧ ¬ extendible g a.1 b.1 p ∧
      ∀ q : List Pin,q ⊆ p → q.length < (if adjacent g a.1 b.1 then 4 else 3) →
        extendible g a.1 b.1 q by
    obtain ⟨p,good,bad,small⟩ := this
    have hit : ∃ q : List Pin,q ⊆ p ∧ denied q := by
      by_contra no
      exact bad ((exactly p good).mpr no)
    obtain ⟨q,sub,blocked⟩ := hit
    exact (exactly q (independent_subset sub good)).mp (small q sub (arity q blocked))
      ⟨q,(fun _ h => h),blocked⟩
  cases edge : adjacent g a.1 b.1
  · obtain ⟨p,_,good,bad,small⟩ := nonadjacent_sharp free min ha edge
    exact ⟨p,good,bad,small⟩
  · obtain ⟨p,_,good,bad,small⟩ := adjacent_sharp free min ha hb edge
    exact ⟨p,good,bad,small⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface
