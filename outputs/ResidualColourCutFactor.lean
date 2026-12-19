import ResidualColourOnePortPeelRun

/-! Factor three-colourability across a single shared vertex by rotating the local palette. -/
namespace CanonicalResidual.ColourApexFold.CutFactor

open TwoPortProjection.Discovery (component mem_component)
open OnePortPeel (Enclosed)

abbrev Cut := Nat × List Nat

def left (g : Graph) (cut : Cut) : List Nat :=
  g.1.filter fun v => v == cut.1 || cut.2.contains v

def right (g : Graph) (cut : Cut) : List Nat :=
  g.1.filter fun v => !cut.2.contains v

def Valid (g : Graph) (cut : Cut) : Prop :=
  Enclosed g (some cut.1) cut.2 ∧ ∃ u ∈ g.1,u ≠ cut.1 ∧ u ∉ cut.2

theorem mem_left {g : Graph} {cut : Cut} {v : Nat} :
    v ∈ left g cut ↔ v ∈ g.1 ∧ (v = cut.1 ∨ v ∈ cut.2) := by
  simp only [left,List.mem_filter,Bool.or_eq_true_iff,beq_iff_eq,List.contains_iff_mem]

theorem mem_right {g : Graph} {cut : Cut} {v : Nat} :
    v ∈ right g cut ↔ v ∈ g.1 ∧ v ∉ cut.2 := by
  simp only [right,List.mem_filter,Bool.not_eq_true']
  exact and_congr_right' (Bool.eq_false_iff.trans (not_congr List.contains_iff_mem))

theorem left_sublist (g : Graph) (cut : Cut) : (left g cut).Sublist g.1 := List.filter_sublist

theorem right_sublist (g : Graph) (cut : Cut) : (right g cut).Sublist g.1 := List.filter_sublist

theorem restrict_proper {g : Graph} {r : List Nat} {paint : Nat → Fin 3}
    (fit : Proper g paint) (sub : r ⊆ g.1) : Proper (induce g r) paint :=
  fun u hu v hv edge => fit u (sub hu) v (sub hv) ((induced_adjacent hu hv).symm.trans edge)

theorem split_models {g : Graph} {cut : Cut} (closed : Enclosed g (some cut.1) cut.2)
    {inside outside : Nat → Fin 3}
    (localFit : Proper (induce g (left g cut)) inside) (otherFit : Proper (induce g (right g cut)) outside) :
    ∃ f : Nat → Fin 3,Proper g f ∧ ∀ v ∈ right g cut,f v = outside v := by
  let adjusted (v : Nat) : Fin 3 := (inside v - inside cut.1) + outside cut.1
  have atPort : adjusted cut.1 = outside cut.1 := by simp [adjusted]
  have inject : ∀ a b,adjusted a = adjusted b → inside a = inside b := by
    intro a b same
    exact sub_left_inj.mp (add_right_cancel same)
  let paint (v : Nat) := if v ∈ cut.2 then adjusted v else outside v
  have out {v : Nat} (h : v ∉ cut.2) : paint v = outside v := ite_eq_right h
  have inn {v : Nat} (h : v ∈ cut.2) : paint v = adjusted v := ite_eq_left h
  have mark {v : Nat} (h : v ∈ cut.2) : v ∈ left g cut :=
    mem_left.mpr ⟨closed.contained h,.inr h⟩
  obtain ⟨used,apart⟩ := closed.outside cut.1 rfl
  have join : cut.1 ∈ left g cut := mem_left.mpr ⟨used,.inl rfl⟩
  have anchor : paint cut.1 = adjusted cut.1 := (out apart).trans atPort.symm
  have fromLeft (u v : Nat) (hu : u ∈ cut.2) (hv : v ∈ g.1)
      (edge : adjacent g u v = true) : paint u ≠ paint v := by
    rcases closed.closed u hu v hv edge with eq | together
    · have name : v = cut.1 := (Option.some.inj eq).symm
      subst v
      rw [inn hu,anchor]
      exact fun same => localFit u (mark hu) cut.1 join
        ((induced_adjacent (g := g) (mark hu) join).trans edge) (inject u cut.1 same)
    · rw [inn hu,inn together]
      exact fun same => localFit u (mark hu) v (mark together)
        ((induced_adjacent (g := g) (mark hu) (mark together)).trans edge) (inject u v same)
  refine ⟨paint,fun u hu v hv edge => ?_,fun v hv => out (mem_right.mp hv).2⟩
  by_cases a : u ∈ cut.2
  · exact fromLeft u v a hv edge
  by_cases b : v ∈ cut.2
  · exact (fromLeft v u b hu ((adjacent_symm _ _ _).trans edge)).symm
  have r₁ : u ∈ right g cut := mem_right.mpr ⟨hu,a⟩
  have r₂ : v ∈ right g cut := mem_right.mpr ⟨hv,b⟩
  rw [out a,out b]
  exact otherFit u r₁ v r₂ ((induced_adjacent (g := g) r₁ r₂).trans edge)

theorem split_exact {g : Graph} {cut : Cut} (valid : Valid g cut) :
    Colourable (induce g (left g cut)) 3 ∧ Colourable (induce g (right g cut)) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨f,fit,_⟩ := split_models valid.1 ha hb
    exact ⟨f,fit⟩
  · rintro ⟨f,fit⟩
    exact ⟨⟨f,restrict_proper fit (left_sublist g cut).subset⟩,
      ⟨f,restrict_proper fit (right_sublist g cut).subset⟩⟩

def atPort (g : Graph) (p : Nat) : Option Cut :=
  let off := OnePortPeel.frame g (some p)
  off.1.head?.bind fun seed =>
    let r := component (off,seed)
    if off.1.any (fun v => !r.contains v) then some (p,r) else none

def locate (g : Graph) : Option Cut := g.1.findSome? (atPort g)

theorem at_port_valid {g : Graph} {p : Nat} (listed : p ∈ g.1) {cut : Cut}
    (answer : atPort g p = some cut) : Valid g cut := by
  let off := OnePortPeel.frame g (some p)
  change (off.1.head?.bind fun seed => let r := component (off,seed); if off.1.any (fun v => !r.contains v) then some (p,r) else none) = some cut at answer
  cases h : off.1.head? with
  | none => simp [h] at answer
  | some seed =>
    let r := component (off,seed)
    have shaped : (if off.1.any (fun v => !r.contains v) then some (p,r) else none) = some cut := by
      simpa only [h,Option.bind_some,r] using answer
    split at shaped
    · rename_i someOther
      cases shaped
      have head : seed ∈ off.1 := List.mem_of_head? h
      have ports : some p ∈ none::g.1.dedup.map some :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_dedup.mpr listed))
      obtain ⟨u,live,missed⟩ := List.any_eq_true.mp someOther
      obtain ⟨there,offPort⟩ := OnePortPeel.mem_available.mp live
      have absent : r.contains u = false := by simpa only [Bool.not_eq_true'] using missed
      exact ⟨OnePortPeel.component_enclosed ports head,u,there,
        fun same => offPort (congrArg some same.symm),
        fun present => Bool.false_ne_true (absent.symm.trans
          (List.contains_iff_mem.mpr present))⟩
    · contradiction

theorem locate_valid {g : Graph} {cut : Cut} (answer : locate g = some cut) :
    Valid g cut := by
  obtain ⟨p,live,found⟩ := List.exists_of_findSome?_eq_some answer
  exact at_port_valid live found

theorem sizes_sum {g : Graph} {cut : Cut} (distinct : g.1.Nodup) (valid : Valid g cut) :
    (left g cut).length + (right g cut).length = g.1.length + 1 := by
  obtain ⟨live,off⟩ := valid.1.outside cut.1 rfl
  have union : (left g cut).toFinset ∪ (right g cut).toFinset = g.1.toFinset := by
    ext u
    simp only [Finset.mem_union,List.mem_toFinset,mem_left,mem_right]
    by_cases h : u ∈ cut.2 <;> simp [h] <;> tauto
  have both : (left g cut).toFinset ∩ (right g cut).toFinset = {cut.1} := by
    ext u
    simp only [Finset.mem_inter,List.mem_toFinset,mem_left,mem_right,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_,eq | near⟩,_,away⟩
      · exact eq
      · exact (away near).elim
    · rintro rfl
      exact ⟨⟨live,.inl rfl⟩,live,off⟩
  have total := Finset.card_union_add_card_inter (left g cut).toFinset (right g cut).toFinset
  rw [union,both,Finset.card_singleton,List.toFinset_card_of_nodup distinct,
    List.toFinset_card_of_nodup ((left_sublist g cut).nodup distinct),
    List.toFinset_card_of_nodup ((right_sublist g cut).nodup distinct)] at total
  exact total.symm

private theorem length_two {xs : List Nat} {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) :
    2 ≤ xs.length := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    cases rest with
    | nil => simp only [List.mem_singleton] at ha hb; exact (ne (ha.trans hb.symm)).elim
    | cons y later => simp

theorem sizes_two {g : Graph} {cut : Cut} (valid : Valid g cut) :
    2 ≤ (left g cut).length ∧ 2 ≤ (right g cut).length := by
  obtain ⟨live,off⟩ := valid.1.outside cut.1 rfl
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ valid.1.nonempty
  obtain ⟨b,hb,apart,missed⟩ := valid.2
  exact ⟨length_two (mem_left.mpr ⟨live,.inl rfl⟩)
    (mem_left.mpr ⟨valid.1.contained ha,.inr ha⟩) (fun eq => off (eq.symm ▸ ha)),
    length_two (mem_right.mpr ⟨live,off⟩) (mem_right.mpr ⟨hb,missed⟩) apart.symm⟩

theorem sizes_strict {g : Graph} {cut : Cut} (distinct : g.1.Nodup) (valid : Valid g cut) :
    (left g cut).length < g.1.length ∧ (right g cut).length < g.1.length := by
  have joint := sizes_sum distinct valid
  have two := sizes_two valid
  omega

end CanonicalResidual.ColourApexFold.CutFactor
