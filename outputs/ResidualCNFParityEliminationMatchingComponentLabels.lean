import ResidualCNFParityEliminationMatchingPairComponents

/-! The existing two-hop labels identify conflict components of at most three live options. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open ChoicePair

set_option maxHeartbeats 4600000
set_option maxRecDepth 12000

private abbrev conflicts (f : ParityCNF) (a b : Choice) : Prop :=
  ChoiceMatching.conflict (labelFrame f) a b = true

def componentLabel (f : ParityCNF) : Choice → Choice :=
  ChoiceMatching.label (labelFrame f) (pool f)

private theorem edge_ne {f : ParityCNF} {a b : Choice} (edge : conflicts f a b) : a ≠ b := by
  intro eq
  subst b
  unfold conflicts at edge
  simp [ChoiceMatching.conflict] at edge

private theorem edge_reverse {f : ParityCNF} {a b : Choice} (edge : conflicts f a b) : conflicts f b a :=
  (conflict_symm _ _ _).symm.trans edge

theorem component_card_le {f : ParityCNF} (admitted : ready (Fundamental.prepare f) = true)
    (small : SmallComponents f) {root : Choice} (hr : root ∈ pool f) {xs : Finset Choice}
    (reached : ∀ v ∈ xs, v ∈ pool f ∧ Relation.EqvGen (Clash f) root.2.1 v.2.1) : xs.card ≤ 3 := by
  obtain ⟨names,bound,contains⟩ := small root.2.1 (live_of_choice hr)
  have inj : Set.InjOn (fun v : Choice => v.2.1) xs :=
    fun _ ha _ hb same => port_injective admitted (reached _ ha).1 (reached _ hb).1 same
  have sub : xs.image (fun v : Choice => v.2.1) ⊆ names.toFinset := by
    intro v seen
    obtain ⟨a,inXs,rfl⟩ := Finset.mem_image.mp seen
    exact List.mem_toFinset.mpr (contains _ (reached a inXs).2)
  calc
    xs.card = (xs.image (fun v : Choice => v.2.1)).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ names.toFinset.card := Finset.card_le_card sub
    _ ≤ names.length := List.toFinset_card_le names
    _ ≤ 3 := bound

private theorem distance_moves {f : ParityCNF} (admitted : ready (Fundamental.prepare f) = true)
    (small : SmallComponents f) {a b x : Choice} (ha : a ∈ pool f) (hb : b ∈ pool f) (hx : x ∈ pool f)
    (ab : conflicts f a b) (close : ChoiceMatching.near (labelFrame f) (pool f) a x = true) :
    ChoiceMatching.near (labelFrame f) (pool f) b x = true := by
  have ba := edge_reverse ab
  simp only [ChoiceMatching.near,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at close ⊢
  by_cases ax : a = x
  · exact Or.inl (Or.inr (ax ▸ ba))
  by_cases bx : b = x
  · exact Or.inl (Or.inl bx)
  rcases close with (same | axEdge) | ⟨m,hm,am,mx⟩
  · exact (ax same).elim
  · exact Or.inr ⟨a,ha,ba,axEdge⟩
  by_cases bm : b = m
  · exact Or.inl (Or.inr (bm.symm ▸ mx))
  exfalso
  have cap := component_card_le admitted small ha (xs := {a,b,m,x}) ?_
  · have four : ({a,b,m,x} : Finset Choice).card = 4 := by
      simp [edge_ne ab,edge_ne am,edge_ne mx,ax,bx,bm]
    omega
  · intro v used
    simp only [Finset.mem_insert,Finset.mem_singleton] at used
    have reachesB := Relation.EqvGen.rel _ _ (clash_of_conflict admitted ha hb ab)
    have reachesM := Relation.EqvGen.rel _ _ (clash_of_conflict admitted ha hm am)
    have reachesX := reachesM.trans _ _ _ (Relation.EqvGen.rel _ _ (clash_of_conflict admitted hm hx mx))
    rcases used with rfl | rfl | rfl | rfl
    · exact ⟨ha,.refl _⟩
    · exact ⟨hb,reachesB⟩
    · exact ⟨hm,reachesM⟩
    · exact ⟨hx,reachesX⟩

theorem conflict_label_eq {f : ParityCNF} (admitted : ready (Fundamental.prepare f) = true)
    (small : SmallComponents f) {a b : Choice} (ha : a ∈ pool f) (hb : b ∈ pool f)
    (ab : conflicts f a b) : componentLabel f a = componentLabel f b := by
  unfold componentLabel ChoiceMatching.label
  have found : (pool f).find? (ChoiceMatching.near (labelFrame f) (pool f) a) =
      (pool f).find? (ChoiceMatching.near (labelFrame f) (pool f) b) := by
    apply List.find?_congr
    intro x hx
    apply Bool.eq_iff_iff.mpr
    exact ⟨distance_moves admitted small ha hb hx ab,
      distance_moves admitted small hb ha hx (edge_reverse ab)⟩
  rw [found]
  cases atB : (pool f).find? (ChoiceMatching.near (labelFrame f) (pool f) b) with
  | none => exact (False.elim ((List.find?_eq_none.mp atB) b hb (by simp [ChoiceMatching.near])))
  | some _ => rfl

theorem label_reachable {f : ParityCNF} (admitted : ready (Fundamental.prepare f) = true)
    {a : Choice} (ha : a ∈ pool f) :
    Relation.EqvGen (Clash f) a.2.1 (componentLabel f a).2.1 := by
  unfold componentLabel ChoiceMatching.label
  cases found : (pool f).find? (ChoiceMatching.near (labelFrame f) (pool f) a) with
  | none => exact .refl _
  | some b =>
    have hb := List.mem_of_find?_eq_some found
    have close := List.find?_some found
    simp only [ChoiceMatching.near,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at close
    rcases close with (rfl | edge) | ⟨m,hm,am,mb⟩
    · exact .refl _
    · exact .rel _ _ (clash_of_conflict admitted ha hb edge)
    · exact .trans _ _ _ (.rel _ _ (clash_of_conflict admitted ha hm am))
        (.rel _ _ (clash_of_conflict admitted hm hb mb))

def componentFibre (f : ParityCNF) (label : Choice) : Finset Choice :=
  (pool f).toFinset.filter (fun a => componentLabel f a = label)

theorem componentFibre_card_le {f : ParityCNF} (admitted : ready (Fundamental.prepare f) = true)
    (small : SmallComponents f) (label : Choice) : (componentFibre f label).card ≤ 3 := by
  classical
  by_cases none : componentFibre f label = ∅
  · simp [none]
  obtain ⟨root,hr⟩ := Finset.nonempty_iff_ne_empty.mpr none
  obtain ⟨hrPool,rootLabel⟩ := Finset.mem_filter.mp hr
  have inPool := List.mem_toFinset.mp hrPool
  apply component_card_le admitted small inPool
  intro v used
  obtain ⟨hvPool,vLabel⟩ := Finset.mem_filter.mp used
  have liveV := List.mem_toFinset.mp hvPool
  have toRoot := label_reachable admitted inPool
  have toV := label_reachable admitted liveV
  rw [rootLabel] at toRoot
  rw [vLabel] at toV
  exact ⟨liveV,.trans _ _ _ toRoot (.symm _ _ toV)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
