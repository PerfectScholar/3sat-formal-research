import ResidualColourTwoPortExamples
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsComponents

/-! Recover a bounded closed region from a connected component after deleting its ports. -/
namespace CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

abbrev Cut := Graph × Edge
abbrev Region := Edge × List Nat

def available (q : Cut) : List Nat :=
  q.1.1.dedup.filter fun v => v != q.2.1 && v != q.2.2

theorem mem_available {q : Cut} {v : Nat} :
    v ∈ available q ↔ v ∈ q.1.1 ∧ v ≠ q.2.1 ∧ v ≠ q.2.2 := by
  simp only [available,List.mem_filter,List.mem_dedup,Bool.and_eq_true,bne_iff_ne]

def frame (q : Cut) : Graph := induce q.1 (available q)

def component (q : Graph × Nat) : List Nat := TerminalCut.Ports.flood q.1.2 q.1.1 q.2

theorem mem_component {q : Graph × Nat} {v : Nat} :
    v ∈ component q ↔ v ∈ q.1.1 ∧ Merge.Walk q.1.2 q.2 v :=
  TerminalCut.Ports.flood_exact

private theorem arc_in_source {q : Cut} {x y : Nat} (a : Merge.Arc (frame q).2 x y) :
    x ∈ available q ∧ y ∈ available q ∧ adjacent q.1 x y = true := by
  have pins {e : Edge} (used : e ∈ (frame q).2) :
      e.1 ∈ available q ∧ e.2 ∈ available q ∧ e ∈ q.1.2 := by
    have h := List.mem_filter.mp used
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h.2
    exact ⟨List.contains_iff_mem.mp u,List.contains_iff_mem.mp v,h.1⟩
  rcases a with h | h
  · obtain ⟨hx,hy,edge⟩ := pins h
    exact ⟨hx,hy,adjacent_iff.mpr (.inl edge)⟩
  · obtain ⟨hy,hx,edge⟩ := pins h
    exact ⟨hx,hy,adjacent_iff.mpr (.inr edge)⟩

theorem component_enclosed {q : Cut} {seed : Nat} (first : q.2.1 ∈ q.1.1)
    (last : q.2.2 ∈ q.1.1) (apart : q.2.1 ≠ q.2.2) : Enclosed q.1 q.2 (component (frame q,seed)) := by
  refine ⟨first,last,apart,fun x hx => (mem_available.mp (mem_component.mp hx).1).1,?_,?_,?_⟩
  · intro used
    exact (mem_available.mp (mem_component.mp used).1).2.1 rfl
  · intro used
    exact (mem_available.mp (mem_component.mp used).1).2.2 rfl
  · intro x hx y hy edge
    by_cases h₁ : y = q.2.1
    · exact .inl h₁
    by_cases h₂ : y = q.2.2
    · exact .inr (.inl h₂)
    obtain ⟨inside,path⟩ := mem_component.mp hx
    have availableY : y ∈ available q := mem_available.mpr ⟨hy,h₁,h₂⟩
    have h : Merge.Arc (frame q).2 x y :=
      adjacent_iff.mp ((induced_adjacent (g := q.1) inside availableY).trans edge)
    exact .inr (.inr (mem_component.mpr ⟨availableY,path.tail h⟩))

theorem component_in_enclosure {q : Cut} {r : List Nat} (closed : Enclosed q.1 q.2 r)
    {seed : Nat} (starts : seed ∈ r) : component (frame q,seed) ⊆ r := by
  intro x used
  have walk := (mem_component.mp used).2
  clear used
  induction walk with
  | refl => exact starts
  | tail _ link ih =>
    obtain ⟨_,inside,edge⟩ := arc_in_source link
    obtain ⟨listed,away₁,away₂⟩ := mem_available.mp inside
    rcases closed.isolated _ ih _ listed edge with h | h | h
    · exact (away₁ h).elim
    · exact (away₂ h).elim
    · exact h

private theorem component_size {q : Cut} {r : List Nat} (closed : Enclosed q.1 q.2 r)
    {seed : Nat} (starts : seed ∈ r) : (component (frame q,seed)).length ≤ r.length :=
  List.Nodup.length_le_of_subset (((List.nodup_dedup _).filter _).filter _)
    (component_in_enclosure closed starts)

def smallComponent (cap : Nat) (q : Graph × Nat) : Option (List Nat) :=
  let r := component q
  if r.length ≤ cap then some r else none

def chooseComponent (cap : Nat) (g : Graph) : Option (List Nat) :=
  g.1.findSome? fun seed => smallComponent cap (g,seed)

def offer (cap : Nat) (q : Cut) : Option Region :=
  (chooseComponent cap (frame q)).map (q.2,·)

def pairs (g : Graph) : List Edge :=
  (PairQuotient.pool g.1.dedup).filter fun e => e.1 != e.2

theorem mem_pairs {g : Graph} {e : Edge} : e ∈ pairs g ↔ e.1 ∈ g.1 ∧ e.2 ∈ g.1 ∧ e.1 < e.2 := by
  rw [pairs,List.mem_filter,PairQuotient.mem_pool,bne_iff_ne]
  simp [List.mem_dedup,lt_iff_le_and_ne,and_assoc]

def locate (cap : Nat) (g : Graph) : Option Region :=
  (pairs g).findSome? fun e => offer cap (g,e)

theorem eligibleRegion_exact {cap : Nat} {p : Proposal} :
    eligibleRegion cap p = true ↔ (p.2.2 ≠ [] ∧ p.2.2.length ≤ cap) ∧ Enclosed p.1 p.2.1 p.2.2 := by
  simp [eligibleRegion,Bool.and_eq_true,closedCheck_exact]

theorem locate_sound {cap : Nat} {g : Graph} {found : Region} (hit : locate cap g = some found) :
    eligibleRegion cap (g,found) = true := by
  obtain ⟨e,used,test⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨first,last,apart⟩ := mem_pairs.mp used
  unfold offer at test
  cases h : chooseComponent cap (frame (g,e)) with
  | none => simp [h] at test
  | some r =>
    have eq : (e,r) = found := by simpa only [h,Option.map_some,Option.some.injEq] using test
    subst found
    obtain ⟨seed,listed,small⟩ := List.exists_of_findSome?_eq_some h
    dsimp only [smallComponent] at small
    split at small
    · rename_i bound
      cases small
      have present : seed ∈ component (frame (g,e),seed) := mem_component.mpr ⟨listed,.refl⟩
      exact eligibleRegion_exact.mpr ⟨⟨List.ne_nil_of_mem present,bound⟩,
        component_enclosed (q := (g,e)) (seed := seed) first last apart.ne⟩
    · contradiction

private theorem swapped {g : Graph} {e : Edge} {r : List Nat} (h : Enclosed g e r) :
    Enclosed g (e.2,e.1) r := by
  refine ⟨h.secondary,h.primary,h.distinct.symm,h.contained,h.secondaryOutside,h.primaryOutside,?_⟩
  intro x hx y hy link
  rcases h.isolated x hx y hy link with h₁ | h₂ | hr
  · exact .inr (.inl h₁)
  · exact .inl h₂
  · exact .inr (.inr hr)

private theorem offer_exists {cap : Nat} {q : Cut} {r : List Nat} (closed : Enclosed q.1 q.2 r)
    (bounded : r.length ≤ cap) (seed : Nat) (present : seed ∈ r) : offer cap q ≠ none := by
  have good : seed ∈ (frame q).1 := mem_available.mpr
    ⟨closed.contained present,fun h => closed.primaryOutside (h ▸ present),
      fun h => closed.secondaryOutside (h ▸ present)⟩
  have size := (component_size closed present).trans bounded
  have hit : smallComponent cap (frame q,seed) ≠ none := by simp [smallComponent,size]
  have picked : chooseComponent cap (frame q) ≠ none := by
    intro none
    exact hit (List.findSome?_eq_none_iff.mp none seed good)
  unfold offer
  cases h : chooseComponent cap (frame q) with
  | none => exact (picked h).elim
  | some inside => simp

theorem locate_complete {cap : Nat} {g : Graph} {e : Edge} {r : List Nat}
    (can : eligibleRegion cap (g,e,r) = true) : locate cap g ≠ none := by
  obtain ⟨⟨used,size⟩,closed⟩ := eligibleRegion_exact.mp can
  obtain ⟨seed,present⟩ : ∃ v : Nat,v ∈ r := by
    cases r with
    | nil => exact (used rfl).elim
    | cons v tail => exact ⟨v,List.mem_cons_self⟩
  intro no
  have none := List.findSome?_eq_none_iff.mp no
  rcases lt_or_gt_of_ne closed.distinct with up | down
  · have eIn : e ∈ pairs g := mem_pairs.mpr ⟨closed.primary,closed.secondary,up⟩
    exact offer_exists closed size seed present (none e eIn)
  · have eIn : (e.2,e.1) ∈ pairs g := mem_pairs.mpr ⟨closed.secondary,closed.primary,down⟩
    exact offer_exists (swapped closed) size seed present (none _ eIn)

theorem locate_iff (cap : Nat) (g : Graph) : locate cap g ≠ none ↔
    ∃ e r,eligibleRegion cap (g,e,r) = true := by
  constructor
  · intro someResult
    cases h : locate cap g with
    | none => exact (someResult h).elim
    | some p => exact ⟨p.1,p.2,locate_sound h⟩
  · rintro ⟨_,_,can⟩
    exact locate_complete can

end CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery
