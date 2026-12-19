import ResidualColourCutFactor
import ResidualColourTileScan

/-! Cutting across a shared edge preserves plain three-colourability. -/
namespace CanonicalResidual.ColourApexFold.EdgeCutFactor

open TwoPortProjection (Enclosed exterior_member interior_member phase_orbit)
open TwoPortProjection.Discovery (frame component mem_available mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

abbrev Cut := Edge × List Nat

def left (g : Graph) (cut : Cut) : List Nat :=
  g.1.filter fun v => (v == cut.1.1 || v == cut.1.2) || cut.2.contains v

def right (g : Graph) (cut : Cut) : List Nat := CutFactor.right g (cut.1.1,cut.2)

def Valid (g : Graph) (cut : Cut) : Prop :=
  Enclosed g cut.1 cut.2 ∧ adjacent g cut.1.1 cut.1.2 = true ∧
    cut.2 ≠ [] ∧ ∃ u ∈ (frame (g,cut.1)).1,u ∉ cut.2

theorem mem_left {g : Graph} {cut : Cut} {v : Nat} :
    v ∈ left g cut ↔ v ∈ g.1 ∧ (v = cut.1.1 ∨ v = cut.1.2 ∨ v ∈ cut.2) := by
  simp only [left,List.mem_filter,Bool.or_eq_true_iff,beq_iff_eq,List.contains_iff_mem,or_assoc]

theorem mem_right {g : Graph} {cut : Cut} {v : Nat} :
    v ∈ right g cut ↔ v ∈ g.1 ∧ v ∉ cut.2 := CutFactor.mem_right

theorem left_sublist (g : Graph) (cut : Cut) : (left g cut).Sublist g.1 := List.filter_sublist

theorem right_sublist (g : Graph) (cut : Cut) : (right g cut).Sublist g.1 := List.filter_sublist

theorem split_exact {g : Graph} {cut : Cut} (closed : Enclosed g cut.1 cut.2)
    (adj : adjacent g cut.1.1 cut.1.2 = true) :
    Colourable (induce g (left g cut)) 3 ∧ Colourable (induce g (right g cut)) 3 ↔ Colourable g 3 := by
  have firstOut : cut.1.1 ∈ (TwoPortProjection.exterior g cut.2).1 :=
    exterior_member.mpr ⟨closed.primary,closed.primaryOutside⟩
  have lastOut : cut.1.2 ∈ (TwoPortProjection.exterior g cut.2).1 :=
    exterior_member.mpr ⟨closed.secondary,closed.secondaryOutside⟩
  have firstIn : cut.1.1 ∈ left g cut := mem_left.mpr ⟨closed.primary,.inl rfl⟩
  have lastIn : cut.1.2 ∈ left g cut := mem_left.mpr ⟨closed.secondary,.inr (.inl rfl)⟩
  have inside : ∀ {x : Nat},x ∈ (TwoPortProjection.interior g cut.1 cut.2).1 → x ∈ left g cut := by
    intro x used
    rcases interior_member.mp used with rfl | rfl | h
    · exact firstIn
    · exact lastIn
    · exact mem_left.mpr ⟨closed.contained h,.inr (.inr h)⟩
  constructor
  · rintro ⟨⟨a,inner⟩,⟨b,outer⟩⟩
    have inner' : Proper (TwoPortProjection.interior g cut.1 cut.2) a := by
      intro x hx y hy edge
      exact inner x (inside hx) y (inside hy)
        ((induced_adjacent (inside hx) (inside hy)).trans ((induced_adjacent hx hy).symm.trans edge))
    change Proper (TwoPortProjection.exterior g cut.2) b at outer
    have neInner := inner _ firstIn _ lastIn ((induced_adjacent firstIn lastIn).trans adj)
    have neOuter := outer _ firstOut _ lastOut ((induced_adjacent firstOut lastOut).trans adj)
    have phase := (phase_orbit g cut.1 cut.2 (a cut.1.1) (a cut.1.2)).mpr ⟨a,inner',rfl,rfl⟩
    rw [decide_eq_false_iff_not.mpr neInner] at phase
    apply (TwoPortProjection.colourable_split closed).mpr
    exact ⟨b,outer,by rw [decide_eq_false_iff_not.mpr neOuter]; exact phase⟩
  · rintro ⟨f,fit⟩
    exact ⟨⟨f,CutFactor.restrict_proper fit (left_sublist g cut).subset⟩,
      ⟨f,CutFactor.restrict_proper fit (right_sublist g cut).subset⟩⟩

def fromFrame (p : (Graph × Edge) × Graph) : Option Cut :=
  p.2.1.head?.bind fun seed =>
    let r := component (p.2,seed)
    if p.2.1.any (fun v => !r.contains v) then some (p.1.2,r) else none

def atPair (g : Graph) (e : Edge) : Option Cut :=
  if adjacent g e.1 e.2 then fromFrame ((g,e),frame (g,e)) else none

def locate (g : Graph) : Option Cut := (TileScan.orderedCuts g).findSome? (atPair g)

private theorem listed_live {g : Graph} {e : Edge} (used : e ∈ TileScan.orderedCuts g) :
    e.1 ∈ g.1 ∧ e.2 ∈ g.1 ∧ e.1 ≠ e.2 := by
  rcases List.mem_append.mp used with h | h
  · obtain ⟨a,b,lt⟩ := TwoPortProjection.Discovery.mem_pairs.mp h
    exact ⟨a,b,lt.ne⟩
  · obtain ⟨f,listed,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b,lt⟩ := TwoPortProjection.Discovery.mem_pairs.mp listed
    exact ⟨b,a,lt.ne.symm⟩

theorem at_pair_valid {g : Graph} {e : Edge} (first : e.1 ∈ g.1) (last : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) {cut : Cut} (answer : atPair g e = some cut) : Valid g cut := by
  unfold atPair at answer
  split at answer
  · rename_i adj
    let off := frame (g,e)
    change fromFrame ((g,e),off) = some cut at answer
    cases head : off.1.head? with
    | none => simp [fromFrame,head] at answer
    | some seed =>
      let r := component (off,seed)
      have shape : (if off.1.any (fun v => !r.contains v) then some (e,r) else none) = some cut := by
        simpa only [fromFrame,head,Option.bind_some,r] using answer
      split at shape
      · rename_i someOther
        cases shape
        have starts : seed ∈ off.1 := List.mem_of_head? head
        have listed : seed ∈ r := mem_component.mpr ⟨starts,.refl⟩
        obtain ⟨v,live,missed⟩ := List.any_eq_true.mp someOther
        exact ⟨TwoPortProjection.Discovery.component_enclosed (q := (g,e)) (seed := seed) first last apart,adj,
          List.ne_nil_of_mem listed,v,live,fun found => (by simpa using missed : v ∉ r) found⟩
      · contradiction
  · contradiction

theorem locate_valid {g : Graph} {cut : Cut} (answer : locate g = some cut) : Valid g cut := by
  obtain ⟨e,used,found⟩ := List.exists_of_findSome?_eq_some answer
  obtain ⟨first,last,apart⟩ := listed_live used
  exact at_pair_valid first last apart found

theorem sizes_sum {g : Graph} {cut : Cut} (distinct : g.1.Nodup) (closed : Enclosed g cut.1 cut.2) :
    (left g cut).length + (right g cut).length = g.1.length + 2 := by
  have union : (left g cut).toFinset ∪ (right g cut).toFinset = g.1.toFinset := by
    ext u
    simp only [Finset.mem_union,List.mem_toFinset,mem_left,mem_right]
    by_cases h : u ∈ cut.2
    · simp [h]
    · simp [h]; tauto
  have both : (left g cut).toFinset ∩ (right g cut).toFinset = {cut.1.1,cut.1.2} := by
    ext u
    simp only [Finset.mem_inter,List.mem_toFinset,mem_left,mem_right,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_,eq | eq | near⟩,_,away⟩
      · exact .inl eq
      · exact .inr eq
      · exact (away near).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨closed.primary,.inl rfl⟩,closed.primary,closed.primaryOutside⟩
      · exact ⟨⟨closed.secondary,.inr (.inl rfl)⟩,closed.secondary,closed.secondaryOutside⟩
  have pairCard : ({cut.1.1,cut.1.2} : Finset Nat).card = 2 := by simp [closed.distinct]
  have total := Finset.card_union_add_card_inter (left g cut).toFinset (right g cut).toFinset
  rw [union,both,pairCard,List.toFinset_card_of_nodup distinct,
    List.toFinset_card_of_nodup ((left_sublist g cut).nodup distinct),
    List.toFinset_card_of_nodup ((right_sublist g cut).nodup distinct)] at total
  exact total.symm

private theorem length_three {xs : List Nat} {a b c : Nat} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) : 3 ≤ xs.length := by
  have sub : ({a,b,c} : Finset Nat) ⊆ xs.toFinset := by
    intro x used
    simp only [Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
  have size : ({a,b,c} : Finset Nat).card = 3 := by simp [ab,ca.symm,cb.symm]
  have h := Finset.card_le_card sub
  rw [size] at h
  exact h.trans (List.toFinset_card_le xs)

theorem sizes_three {g : Graph} {cut : Cut} (valid : Valid g cut) :
    3 ≤ (left g cut).length ∧ 3 ≤ (right g cut).length := by
  obtain ⟨closed,_,nonempty,u,used,away⟩ := valid
  obtain ⟨z,listed⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨live,notFirst,notLast⟩ := mem_available.mp used
  refine ⟨length_three (mem_left.mpr ⟨closed.primary,.inl rfl⟩)
      (mem_left.mpr ⟨closed.secondary,.inr (.inl rfl)⟩)
      (mem_left.mpr ⟨closed.contained listed,.inr (.inr listed)⟩) closed.distinct
      (fun h => closed.primaryOutside (h ▸ listed)) (fun h => closed.secondaryOutside (h ▸ listed)),
    length_three (mem_right.mpr ⟨closed.primary,closed.primaryOutside⟩)
      (mem_right.mpr ⟨closed.secondary,closed.secondaryOutside⟩)
      (mem_right.mpr ⟨live,away⟩) closed.distinct notFirst notLast⟩

theorem sizes_strict {g : Graph} {cut : Cut} (distinct : g.1.Nodup) (valid : Valid g cut) :
    (left g cut).length < g.1.length ∧ (right g cut).length < g.1.length := by
  have joint := sizes_sum distinct valid.1
  have three := sizes_three valid
  omega

end CanonicalResidual.ColourApexFold.EdgeCutFactor
