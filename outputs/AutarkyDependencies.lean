import AutarkyProbeMemo

/-! Directed support components for consistent autarky witnesses. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib.Logic.PL Finset Relation

/-- A selected sign needs another sign from a touched row only when it does
    not already satisfy that row itself. -/
def dependencyEdge (f : CNF Nat) (p q : Nat) : Bool :=
  f.any fun c =>
    (c.any fun l => rail (l.1, !l.2) == p) &&
    !(c.any fun l => rail l == p) &&
    (c.any fun l => rail l == q)

theorem dependencyEdge_iff (f : CNF Nat) (p q : Nat) :
    dependencyEdge f p q = true ↔ ∃ c ∈ f,
      (∃ l ∈ c, rail (l.1, !l.2) = p) ∧
      (∀ l ∈ c, rail l ≠ p) ∧ (∃ l ∈ c, rail l = q) := by
  simp [dependencyEdge, List.any_eq_true, Bool.and_eq_true, and_assoc]

private def expand (allowed : Finset Nat) (edge : Nat → Nat → Bool) (seen : Finset Nat) : Finset Nat :=
  seen ∪ allowed.filter (fun q => ∃ p ∈ seen, edge p q = true)

private theorem expand_subset {allowed seen : Finset Nat} (edge : Nat → Nat → Bool)
    (sub : seen ⊆ allowed) : expand allowed edge seen ⊆ allowed := by
  intro v h
  rcases Finset.mem_union.mp h with old | new
  · exact sub old
  · exact (Finset.mem_filter.mp new).1

private theorem subset_expand (allowed : Finset Nat) (edge : Nat → Nat → Bool) (seen : Finset Nat) :
    seen ⊆ expand allowed edge seen := Finset.subset_union_left

private def flood (allowed : Finset Nat) (edge : Nat → Nat → Bool) : Nat → Finset Nat → Finset Nat
  | 0, seen => seen
  | n + 1, seen => flood allowed edge n (expand allowed edge seen)

private theorem flood_contains (allowed : Finset Nat) (edge : Nat → Nat → Bool)
    (n : Nat) (seen : Finset Nat) : seen ⊆ flood allowed edge n seen := by
  induction n generalizing seen with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact (subset_expand allowed edge seen).trans (ih _)

private theorem flood_fixed_at {allowed seen : Finset Nat} {edge : Nat → Nat → Bool}
    (fixed : expand allowed edge seen = seen) (fuel : Nat) : flood allowed edge fuel seen = seen := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa only [flood, fixed] using ih

private theorem flood_fixed (allowed : Finset Nat) (edge : Nat → Nat → Bool)
    (fuel : Nat) (seen : Finset Nat) (sub : seen ⊆ allowed) (enough : allowed.card ≤ fuel + seen.card) :
    expand allowed edge (flood allowed edge fuel seen) = flood allowed edge fuel seen := by
  induction fuel generalizing seen with
  | zero =>
    have bound : allowed.card ≤ seen.card := by simpa using enough
    have eq := Finset.eq_of_subset_of_card_le (expand_subset edge sub)
      (bound.trans (Finset.card_le_card (subset_expand allowed edge seen)))
    change expand allowed edge seen = seen
    exact eq.trans (Finset.eq_of_subset_of_card_le sub bound).symm
  | succ n ih =>
    by_cases stable : expand allowed edge seen = seen
    · rw [flood_fixed_at stable (n + 1), stable]
    · have grows := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset_expand allowed edge seen, Ne.symm stable⟩)
      exact ih _ (expand_subset edge sub) (by omega)

private def Within (allowed : Finset Nat) (edge : Nat → Nat → Bool) (p q : Nat) : Prop :=
  p ∈ allowed ∧ q ∈ allowed ∧ edge p q = true

abbrev DependencyPath (f : CNF Nat) (allowed : Finset Nat) (p q : Nat) : Prop :=
  ReflTransGen (Within allowed (dependencyEdge f)) p q

theorem dependencyPath_edge {f : CNF Nat} {allowed : Finset Nat} {p q : Nat}
    (source : p ∈ allowed) (target : q ∈ allowed) (edge : dependencyEdge f p q = true) :
    DependencyPath f allowed p q := ReflTransGen.single ⟨source, target, edge⟩

private theorem flood_sound (allowed : Finset Nat) (edge : Nat → Nat → Bool) (root fuel : Nat)
    (seen : Finset Nat) (sub : seen ⊆ allowed)
    (sound : ∀ q ∈ seen, ReflTransGen (Within allowed edge) root q) :
    ∀ q ∈ flood allowed edge fuel seen, q ∈ allowed ∧ ReflTransGen (Within allowed edge) root q := by
  induction fuel generalizing seen with
  | zero => exact fun q h => ⟨sub h, sound q h⟩
  | succ n ih =>
    apply ih _ (expand_subset edge sub)
    intro q h
    rcases Finset.mem_union.mp h with old | new
    · exact sound q old
    · obtain ⟨inAllowed, p, previous, forward⟩ := Finset.mem_filter.mp new
      exact (sound _ previous).tail ⟨sub previous, inAllowed, forward⟩

private def reachFrom (allowed : Finset Nat) (edge : Nat → Nat → Bool) (p : Nat) : Finset Nat :=
  flood allowed edge allowed.card (allowed.filter (· = p))

private theorem mem_reachFrom {allowed : Finset Nat} {edge : Nat → Nat → Bool} {p q : Nat}
    (start : p ∈ allowed) :
    q ∈ reachFrom allowed edge p ↔ q ∈ allowed ∧ ReflTransGen (Within allowed edge) p q := by
  let seed := allowed.filter (· = p)
  have sub : seed ⊆ allowed := Finset.filter_subset _ _
  have stable := flood_fixed allowed edge allowed.card seed sub (Nat.le_add_right ..)
  constructor
  · exact flood_sound allowed edge p allowed.card seed sub (by
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]) q
  · rintro ⟨_, path⟩
    have root : p ∈ reachFrom allowed edge p :=
      flood_contains _ _ _ _ (Finset.mem_filter.mpr ⟨start, rfl⟩)
    induction path with
    | refl => exact root
    | tail path last ih =>
      have grown := Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨last.2.1, _, ih last.1, last.2.2⟩) :
          _ ∈ reachFrom allowed edge p ∨ _ ∈ allowed.filter (fun q =>
            ∃ v ∈ reachFrom allowed edge p, edge v q = true))
      change _ ∈ expand allowed edge (flood allowed edge allowed.card seed) at grown
      rwa [stable] at grown

def liveComponent (f : CNF Nat) (allowed : Finset Nat) (p : Nat) : Finset Nat :=
  reachFrom allowed (dependencyEdge f) p ∩ reachFrom allowed (fun a b => dependencyEdge f b a) p

def liveComponents (f : CNF Nat) (allowed : Finset Nat) : Finset (Finset Nat) :=
  allowed.image (liveComponent f allowed)

theorem mem_liveComponent {f : CNF Nat} {allowed : Finset Nat} {p q : Nat} (start : p ∈ allowed) :
    q ∈ liveComponent f allowed p ↔ q ∈ allowed ∧ DependencyPath f allowed p q ∧ DependencyPath f allowed q p := by
  have reverse :
      ReflTransGen (Within allowed (fun a b => dependencyEdge f b a)) p q ↔
        ReflTransGen (Within allowed (dependencyEdge f)) q p := by
    rw [← Relation.reflTransGen_swap]
    constructor <;> intro h <;> exact ReflTransGen.mono (fun _ _ e => ⟨e.2.1, e.1, e.2.2⟩) _ _ h
  simp only [liveComponent, Finset.mem_inter, mem_reachFrom start, reverse]
  tauto

theorem liveComponent_self {f : CNF Nat} {allowed : Finset Nat} {p : Nat} (inside : p ∈ allowed) :
    p ∈ liveComponent f allowed p := (mem_liveComponent inside).mpr ⟨inside, .refl, .refl⟩

theorem liveComponent_subset {f : CNF Nat} {allowed : Finset Nat} {p : Nat} (inside : p ∈ allowed) :
    liveComponent f allowed p ⊆ allowed := fun _ h => ((mem_liveComponent inside).mp h).1

theorem liveComponents_subset {f : CNF Nat} {allowed c : Finset Nat} (inside : c ∈ liveComponents f allowed) :
    c ⊆ allowed := by
  obtain ⟨_, used, rfl⟩ := Finset.mem_image.mp inside
  exact liveComponent_subset used

theorem liveComponents_nonempty {f : CNF Nat} {allowed c : Finset Nat} (inside : c ∈ liveComponents f allowed) :
    c.Nonempty := by
  obtain ⟨p, used, rfl⟩ := Finset.mem_image.mp inside
  exact ⟨p, liveComponent_self used⟩

theorem liveComponent_eq_of_mem {f : CNF Nat} {allowed : Finset Nat} {p q : Nat} (start : p ∈ allowed)
    (inside : q ∈ liveComponent f allowed p) : liveComponent f allowed q = liveComponent f allowed p := by
  have ⟨used, forward, backward⟩ := (mem_liveComponent start).mp inside
  ext r
  rw [mem_liveComponent used, mem_liveComponent start]
  exact ⟨fun ⟨h, a, b⟩ => ⟨h, forward.trans a, b.trans backward⟩,
    fun ⟨h, a, b⟩ => ⟨h, backward.trans a, b.trans forward⟩⟩

theorem liveComponents_disjoint {f : CNF Nat} {allowed a b : Finset Nat}
    (ha : a ∈ liveComponents f allowed) (hb : b ∈ liveComponents f allowed) (different : a ≠ b) :
    Disjoint a b := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.disjoint_left.mpr (fun _ a b =>
    different ((liveComponent_eq_of_mem hp a).symm.trans (liveComponent_eq_of_mem hq b)))

theorem feasible_liveComponents (f : CNF Nat) (allowed : Finset Nat) :
    Feasible f allowed ↔ ∃ c ∈ liveComponents f allowed, Feasible f c := by
  constructor
  · rintro ⟨selected, within, nonempty, safe, consistent⟩
    let cone := reachFrom allowed (dependencyEdge f)
    obtain ⟨p, hp, least⟩ := Finset.exists_min_image selected (fun q => (cone q).card) nonempty
    let component := liveComponent f allowed p
    let witness := selected ∩ component
    have start := within hp
    refine ⟨component, Finset.mem_image.mpr ⟨p, start, rfl⟩, witness, Finset.inter_subset_right,
      ⟨p, Finset.mem_inter.mpr ⟨hp, liveComponent_self start⟩⟩, (relaxed_safe_iff _ _).mpr ?_, ?_⟩
    · intro c hc l hl s mark
      obtain ⟨selectedMark, inside⟩ := Finset.mem_inter.mp mark
      by_cases already : ∃ w ∈ c, rail w = rail (l.1, s)
      · obtain ⟨w, hw, same⟩ := already
        exact ⟨w, hw, same.symm ▸ mark⟩
      · obtain ⟨w, hw, selectedW⟩ := (relaxed_safe_iff _ _).mp safe c hc l hl s selectedMark
        have different : l.2 ≠ s := by
          intro eq
          exact already ⟨l, hl, by rw [← eq]⟩
        have sign : (!l.2) = s := by
          cases a : l.2 <;> cases s <;> simp_all
        have edge : dependencyEdge f (rail (l.1, s)) (rail w) = true :=
          (dependencyEdge_iff _ _ _).mpr
            ⟨c, hc, ⟨l, hl, by rw [sign]⟩, fun v hv eq => already ⟨v, hv, eq⟩, ⟨w, hw, rfl⟩⟩
        obtain ⟨allowedMark, forward, _⟩ := (mem_liveComponent start).mp inside
        have allowedW := within selectedW
        have path := forward.tail (show Within allowed (dependencyEdge f) _ _ from ⟨allowedMark, allowedW, edge⟩)
        have nested : cone (rail w) ⊆ cone p := by
          intro q hq
          obtain ⟨active, reaches⟩ := (mem_reachFrom allowedW).mp hq
          exact (mem_reachFrom start).mpr ⟨active, path.trans reaches⟩
        have same := Finset.eq_of_subset_of_card_le nested (least _ selectedW)
        have self : p ∈ cone p := (mem_reachFrom start).mpr ⟨start, .refl⟩
        have returns := ((mem_reachFrom allowedW).mp (same.symm ▸ self)).2
        exact ⟨w, hw, Finset.mem_inter.mpr ⟨selectedW,
          (mem_liveComponent start).mpr ⟨allowedW, path, returns⟩⟩⟩
    · intro v hv both
      exact consistent v hv ⟨(Finset.mem_inter.mp both.1).1, (Finset.mem_inter.mp both.2).1⟩
  · rintro ⟨c, inside, yes⟩
    exact feasible_mono (liveComponents_subset inside) yes

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.mem_liveComponent
#print axioms AutarkyConflictSearch.liveComponents_disjoint
#print axioms AutarkyConflictSearch.feasible_liveComponents
