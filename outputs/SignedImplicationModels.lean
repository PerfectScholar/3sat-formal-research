import ImplicationAffineHull

/-! Models of a signed implication graph, with independent directions from SCC pairs. -/

namespace SignedImplication

open AffinePivotDefect (F₂)
open ImplicationAffineHull

structure Graph (L : Type) where
  opposite : L → L
  involution : Function.Involutive opposite
  edge : L → L → Prop
  contrapositive : ∀ {a b}, edge a b → edge (opposite b) (opposite a)

variable {L : Type} (g : Graph L)

@[simp] theorem Graph.opp_opp (a : L) : g.opposite (g.opposite a) = a := g.involution a

abbrev Path := Reach g.edge

theorem reverse_path {a b : L} (path : Path g a b) :
    Path g (g.opposite b) (g.opposite a) := by
  induction path with
  | refl => exact .refl
  | tail _ next ih => exact (Relation.ReflTransGen.single (g.contrapositive next)).trans ih

def Same (a b : L) : Prop := Path g a b ∧ Path g b a

theorem same_refl (a : L) : Same g a a := ⟨.refl, .refl⟩

theorem same_symm {a b : L} (h : Same g a b) : Same g b a := ⟨h.2, h.1⟩

theorem same_trans {a b c : L} (h : Same g a b) (k : Same g b c) : Same g a c :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

theorem same_opposite {a b : L} (h : Same g a b) : Same g (g.opposite a) (g.opposite b) :=
  ⟨reverse_path g h.2, reverse_path g h.1⟩

def Pair (a b : L) : Prop := Same g a b ∨ Same g (g.opposite a) b

theorem pair_opposite_right {a b : L} (h : Pair g a b) : Pair g a (g.opposite b) := by
  rcases h with here | other
  · exact Or.inr (same_opposite g here)
  · exact Or.inl (by simpa using same_opposite g other)

theorem pair_symm {a b : L} (h : Pair g a b) : Pair g b a := by
  rcases h with here | other
  · exact Or.inl (same_symm g here)
  · exact Or.inr (by simpa using same_opposite g (same_symm g other))

theorem pair_trans {a b c : L} (h : Pair g a b) (k : Pair g b c) : Pair g a c := by
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (same_trans g h k)
  · exact Or.inr (same_trans g (same_opposite g h) k)
  · exact Or.inr (same_trans g h k)
  · exact Or.inl (same_trans g (by simpa using same_opposite g h) k)

def pairSetoid : Setoid L where
  r := Pair g
  iseqv := ⟨fun a => Or.inl (same_refl g a), fun {_ _} h => pair_symm g h,
    fun {_ _ _} h k => pair_trans g h k⟩

def OppositeValues (x : L → F₂) : Prop := ∀ a, x (g.opposite a) = 1 - x a

def Model (x : L → F₂) : Prop := OppositeValues g x ∧ Respects g.edge x

def Strict (a u : L) : Prop := Path g a u ∧ ¬ Path g u a
def Choice (a u : L) : Prop := Path g a u ∨ Strict g (g.opposite a) u
def Free (a : L) : Prop := ¬ Path g a (g.opposite a) ∧ ¬ Path g (g.opposite a) a

theorem free_opposite {a : L} (free : Free g a) : Free g (g.opposite a) := by
  simpa [Free] using And.intro free.2 free.1

private theorem strict_step {a u v : L} (path : Strict g a u) (edge : g.edge u v) :
    Strict g a v :=
  ⟨path.1.tail edge, fun back => path.2 ((Relation.ReflTransGen.single edge).trans back)⟩

private theorem choice_step {a u v : L} (path : Choice g a u) (edge : g.edge u v) :
    Choice g a v := path.elim (fun p => Or.inl (p.tail edge)) (fun p => Or.inr (strict_step g p edge))

private theorem choice_disjoint {a : L} (free : Free g a) (u : L) :
    ¬ (Choice g a u ∧ Choice g a (g.opposite u)) := by
  rintro ⟨left, right⟩
  rcases left with l | l <;> rcases right with r | r
  · have reverse : Path g u (g.opposite a) := by simpa using reverse_path g r
    exact free.1 (l.trans reverse)
  · exact r.2 (reverse_path g l)
  · have reverse : Path g u (g.opposite a) := by simpa using reverse_path g r
    exact l.2 reverse
  · have reverse : Path g u a := by simpa using reverse_path g r.1
    exact free.2 (l.1.trans reverse)

noncomputable def overlay (x : L → F₂) (keep : L → Prop) (u : L) : F₂ := by
  classical
  exact if keep u then 1 else if keep (g.opposite u) then 0 else x u

theorem overlay_one (x : L → F₂) (keep : L → Prop) {u : L} (yes : keep u) :
    overlay g x keep u = 1 := by simp [overlay, yes]

theorem overlay_zero (x : L → F₂) (keep : L → Prop) {u : L}
    (no : ¬ keep u) (other : keep (g.opposite u)) : overlay g x keep u = 0 := by
  simp [overlay, no, other]

theorem overlay_model {x : L → F₂} (model : Model g x) (keep : L → Prop)
    (forward : ∀ a b, g.edge a b → keep a → keep b)
    (safe : ∀ a, ¬ (keep a ∧ keep (g.opposite a))) :
    Model g (overlay g x keep) := by
  classical
  constructor
  · intro a
    by_cases here : keep a
    · have other : ¬ keep (g.opposite a) := fun h => safe a ⟨here, h⟩
      simp [overlay, here, other]
    · by_cases other : keep (g.opposite a)
      · simp [overlay, here, other]
      · simp [overlay, here, other, model.1 a]
  · intro a b edge aTrue
    by_cases here : keep a
    · exact overlay_one g x keep (forward a b edge here)
    · by_cases other : keep (g.opposite a)
      · simp [overlay, here, other] at aTrue
      · have original : x a = 1 := by simpa [overlay, here, other] using aTrue
        by_cases goes : keep b
        · exact overlay_one g x keep goes
        · have notBack : ¬ keep (g.opposite b) := fun prior =>
            other (forward _ _ (g.contrapositive edge) prior)
          simpa [overlay, goes, notBack] using model.2 a b edge original

theorem path_forces_zero {x : L → F₂} (model : Model g x) {a : L}
    (forced : Path g a (g.opposite a)) : x a = 0 := by
  rcases AffinePivotDefect.bit_cases (x a) with zero | one
  · exact zero
  · have bad := respects_reach model.2 forced one
    rw [model.1 a, one, sub_self] at bad
    contradiction

theorem forced_zero_exact {base : L → F₂} (model : Model g base) (a : L) :
    (∀ x, Model g x → x a = 0) ↔ Path g a (g.opposite a) := by
  constructor
  · intro always
    by_contra notForced
    have safe (u : L) : ¬ (Path g a u ∧ Path g a (g.opposite u)) := by
      rintro ⟨l, r⟩
      have back : Path g u (g.opposite a) := by simpa using reverse_path g r
      exact notForced (l.trans back)
    let y := overlay g base (Path g a)
    have valid : Model g y := overlay_model g model _ (fun _ _ e h => h.tail e) safe
    have yes : y a = 1 := overlay_one g _ _ Relation.ReflTransGen.refl
    exact one_ne_zero (yes.symm.trans (always y valid))
  · exact fun path _ valid => path_forces_zero g valid path

noncomputable def indicator (a u : L) : F₂ := by
  classical
  exact if Pair g a u then 1 else 0

theorem toggle_pair {base : L → F₂} (model : Model g base) (a : L) (free : Free g a) :
    ∃ x y, Model g x ∧ Model g y ∧ x - y = indicator g a := by
  classical
  let x := overlay g base (Choice g a)
  let y := overlay g base (Choice g (g.opposite a))
  have safeX := choice_disjoint g free
  have safeY := choice_disjoint g (free_opposite g free)
  refine ⟨x, y, overlay_model g model _ (fun _ _ e h => choice_step g h e) safeX,
    overlay_model g model _ (fun _ _ e h => choice_step g h e) safeY, ?_⟩
  funext u
  change x u - y u = indicator g a u
  by_cases first : Same g a u
  · have trueX : Choice g a u := Or.inl first.1
    have trueY : Choice g (g.opposite a) (g.opposite u) := Or.inl (same_opposite g first).1
    have falseY : ¬ Choice g (g.opposite a) u := fun h => safeY u ⟨h, trueY⟩
    rw [show x u = 1 from overlay_one g _ _ trueX, show y u = 0 from overlay_zero g _ _ falseY trueY]
    simp [indicator, Pair, first]
  · by_cases second : Same g (g.opposite a) u
    · have trueY : Choice g (g.opposite a) u := Or.inl second.1
      have trueX : Choice g a (g.opposite u) := Or.inl (by simpa using (same_opposite g second).1)
      have falseX : ¬ Choice g a u := fun h => safeX u ⟨h, trueX⟩
      rw [show x u = 0 from overlay_zero g _ _ falseX trueX, show y u = 1 from overlay_one g _ _ trueY]
      have minusOne : -(1 : F₂) = 1 := by decide
      simp [indicator, Pair, second, minusOne]
    · have outside : ¬ Pair g a u := fun h => h.elim first second
      have offChoice (v : L) (off : ¬ Pair g a v) :
          Choice g a v ↔ Choice g (g.opposite a) v := by
        have strictA : Path g a v ↔ Strict g a v :=
          ⟨fun h => ⟨h, fun back => off (Or.inl ⟨h, back⟩)⟩, And.left⟩
        have strictB : Path g (g.opposite a) v ↔ Strict g (g.opposite a) v :=
          ⟨fun h => ⟨h, fun back => off (Or.inr ⟨h, back⟩)⟩, And.left⟩
        simp only [Choice, g.opp_opp, strictA, strictB, or_comm]
      have outsideOther : ¬ Pair g a (g.opposite u) := fun h =>
        outside (by simpa using pair_opposite_right g h)
      have equal : x u = y u := by
        simp only [x, y, overlay, offChoice u outside, offChoice (g.opposite u) outsideOther]
      simp [equal, indicator, outside]

end SignedImplication

#print axioms SignedImplication.forced_zero_exact
#print axioms SignedImplication.toggle_pair
