import ResidualChoiceWidthTwoContraction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.WidthGraph.Examples

open Cslib.Logic.PL

private theorem near_subset_erase (v : Finset Nat) (e : Rel) (r : Nat) :
    near v e r ⊆ v.erase r :=
  fun _ h => let hits := mem_near.mp h; Finset.mem_erase.mpr ⟨hits.2.1,hits.1⟩

theorem width_of_atMostThree {v : Finset Nat} (small : v.card ≤ 3) (e : Rel) : WidthTwo v e := by
  induction v using Finset.strongInductionOn generalizing e with
  | _ v ih =>
    by_cases live : v.Nonempty
    · obtain ⟨r,hr⟩ := live
      have card : (v.erase r).card ≤ 2 := by
        rw [Finset.card_erase_of_mem hr]
        omega
      exact .step r hr ((Finset.card_le_card (near_subset_erase v e r)).trans card)
        (ih (v.erase r) (Finset.erase_ssubset hr) (card.trans (by decide)) (fill e r))
    · have none : v = ∅ := Finset.not_nonempty_iff_eq_empty.mp live
      rw [none]
      exact .empty _

def book (a b : Nat) : Prop := a ≠ b ∧ (a < 2 ∨ b < 2)

theorem book_width (n : Nat) : WidthTwo (Finset.range (n+2)) book := by
  induction n with
  | zero => exact width_of_atMostThree (by simp) _
  | succ n ih =>
    let r := n+2
    let v := Finset.range (n+1+2)
    have live : r ∈ v := Finset.mem_range.mpr (by omega)
    have spokes : near v book r ⊆ ({0,1} : Finset Nat) := by
      intro u hu
      obtain ⟨_,_,_,nearHub⟩ := mem_near.mp hu
      simp only [Finset.mem_insert,Finset.mem_singleton]
      change r < 2 ∨ u < 2 at nearHub
      omega
    have cap : (near v book r).card ≤ 2 :=
      (Finset.card_le_card spokes).trans (by decide)
    apply WidthTwo.step r live cap
    apply under_subgraph ih
    · intro x hx
      obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hx
      have less := Finset.mem_range.mp inside
      exact Finset.mem_range.mpr (by dsimp [r,v] at *; omega)
    · intro x _ y _ ne join
      rcases join with old | ⟨toPivot,_⟩
      · exact old
      · have hub : x < 2 := by
          have route := toPivot.2
          dsimp [r] at route
          omega
        exact ⟨ne,Or.inl hub⟩

theorem book_hub_degree (n : Nat) : (near (Finset.range (n+2)) book 0).card = n+1 := by
  have names : near (Finset.range (n+2)) book 0 = (Finset.range (n+2)).erase 0 := by
    ext i
    rw [mem_near,Finset.mem_erase]
    constructor
    · rintro ⟨mem,away,_⟩
      exact ⟨away,mem⟩
    · rintro ⟨away,mem⟩
      exact ⟨mem,away,away.symm,Or.inl (by decide)⟩
  rw [names,Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
  omega

def clique (a b : Nat) : Prop := a ≠ b

theorem clique_not_widthTwo {n : Nat} (large : 4 ≤ n) : ¬ WidthTwo (Finset.range n) clique := by
  intro known
  obtain ⟨r,hr,cap⟩ := exists_low known ⟨0,Finset.mem_range.mpr (by omega)⟩
  have eq : near (Finset.range n) clique r = (Finset.range n).erase r := by
    ext x
    simp only [mem_near,Finset.mem_erase,clique]
    tauto
  rw [eq,Finset.card_erase_of_mem hr,Finset.card_range] at cap
  omega

def subdivided (a b : Nat) : Prop :=
  (a < 4 ∧ b < 4 ∧ a ≠ b ∧ ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
  (a = 4 ∧ b < 2) ∨ (b = 4 ∧ a < 2)

private theorem subdivided_symm : Std.Symm subdivided := by
  constructor
  intro a b h
  unfold subdivided at h ⊢
  have eq : a ≠ b ↔ b ≠ a := ne_comm
  tauto

theorem subdivision_has_legal_vertex : (near (Finset.range 5) subdivided 4).card = 2 := by
  have eq : near (Finset.range 5) subdivided 4 = {0,1} := by
    ext x
    rw [mem_near,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨_,_,nearFour⟩
      unfold subdivided at nearFour
      omega
    · rintro (rfl | rfl)
      · exact ⟨by decide,by decide,by simp [subdivided]⟩
      · exact ⟨by decide,by decide,by simp [subdivided]⟩
  rw [eq]
  decide

theorem subdivision_not_widthTwo : ¬ WidthTwo (Finset.range 5) subdivided := by
  intro known
  have connected : subdivided 0 4 := by simp [subdivided]
  have merged := width_join (x := 0) (y := 4) known subdivided_symm (by decide) (by decide) (by decide) connected
  apply clique_not_widthTwo (n := 4) (by decide)
  apply under_subgraph merged
  · intro a ha
    have lt := Finset.mem_range.mp ha
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩
  · intro a ha b hb different edge
    have smallA := Finset.mem_range.mp ha
    have smallB := Finset.mem_range.mp hb
    by_cases missing : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
    · rcases missing with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,by simp [subdivided]⟩)
      · exact Or.inr (Or.inr ⟨rfl,by simp [subdivided]⟩)
    · exact Or.inl (Or.inl ⟨smallA,smallB,different,missing⟩)

/- The compact tables restrict positive choices. The subdivider enforces the same color at both ends. -/
open CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs
open CanonicalResidual.FourCube.RecursiveSeparator

def sampleRows : CNF Nat := DepthExamples.guards 5

private def sampleBook : CNF Nat :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)].map
    (fun p => Cycle.deny (3*p.1) (3*p.2))

def sampleSubdivision : CNF Nat :=
  ([(0,2),(0,3),(1,2),(1,3),(2,3)].map (fun p => Cycle.deny (3*p.1) (3*p.2))) ++
    Cycle.edges 0 4 false ++ Cycle.edges 4 1 false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contraction_solves_book : run sampleBook sampleRows = some false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem contraction_stops_at_subdivided_clique :
    (pick (start sampleSubdivision sampleRows)).map Prod.snd = some 4 ∧
      pick (advance (start sampleSubdivision sampleRows)) = none ∧
      emptyDomain (advance (start sampleSubdivision sampleRows)) = false ∧
      run sampleSubdivision sampleRows = none := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem subdivision_residual_degrees :
    let residual := advance (start sampleSubdivision sampleRows)
    residual.1.length = 4 ∧
      (residual.1.all fun r => (neighbors residual.2 r (others residual.1 r)).length == 3) = true := by
  decide +kernel

private theorem sample_rows_shape {r : Clause Nat} (hr : r ∈ sampleRows) :
    ∃ i, r = DepthExamples.triple i := by
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hr
  exact ⟨i,eq.symm⟩

private theorem mapped_denial {xs : List (Nat × Nat)} {r : Clause Nat}
    (hit : r ∈ xs.map (fun p => Cycle.deny (3*p.1) (3*p.2))) :
    ∃ u v : Nat,r = [(u,false),(v,false)] := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨_,_,rfl⟩

private theorem closing_denials {i j : Nat} {r : Clause Nat} (hit : r ∈ Cycle.edges i j false) :
    ∃ u v : Nat,r = [(u,false),(v,false)] := by
  obtain ⟨_,_,another⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp another
  exact ⟨_,_,rfl⟩

theorem sample_setup (base : CNF Nat)
    (allNeg : ∀ r ∈ base, ∃ u v : Nat,r = [(u,false),(v,false)]) :
    (rawQuery (base ++ sampleRows)).2.1 = sampleRows ∧
      ∀ pins : List (Literal Nat),pins ⊆ sampleRows.flatten →
        BinaryAffine.blocked (GuardQuotient.table (rawQuery (base ++ sampleRows))) pins =
          BinaryAffine.blocked base pins := by
  have narrow : FourCube.Context.Binary base := by
    intro r hr
    obtain ⟨_,_,rfl⟩ := allNeg r hr
    exact le_rfl
  have wide : ∀ r ∈ sampleRows,2 < r.length := by
    intro r hr
    obtain ⟨i,rfl⟩ := sample_rows_shape hr
    simp [DepthExamples.triple]
  let q : FourCube.Guarded.Query := (base,sampleRows,([],[],[],[]))
  have packed : rawQuery (base ++ sampleRows) = q := rawQuery_of_parts narrow wide
  rw [packed]
  refine ⟨rfl,?_⟩
  intro pins inside
  apply ChoiceLeaf.negative_pairs_blocked allNeg
  · intro l hl
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (inside hl)
    obtain ⟨v,b⟩ := l
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),b,used⟩))
  · intro l hl
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (inside hl)
    obtain ⟨i,rfl⟩ := sample_rows_shape hr
    simp [DepthExamples.triple] at used
    rcases used with rfl | rfl | rfl <;> rfl

private theorem compare_raw_sample (base : CNF Nat)
    (allNeg : ∀ r ∈ base, ∃ u v : Nat,r = [(u,false),(v,false)]) :
    run (GuardQuotient.table (rawQuery (base ++ sampleRows))) (rawQuery (base ++ sampleRows)).2.1 =
      run base sampleRows := by
  obtain ⟨rows,same⟩ := sample_setup base allNeg
  rw [rows]
  exact run_congr (alphabet := sampleRows.flatten)
    (fun r hr _ hl => List.mem_flatten.mpr ⟨r,hr,hl⟩) (fun pins _ inside => same pins inside)

theorem raw_book_decided : decideWithContraction 0 (sampleBook ++ sampleRows) = some true :=
  decideWithContraction_of_contraction
    ((compare_raw_sample sampleBook (fun _ used => mapped_denial used)).trans contraction_solves_book)

theorem sample_subdivision_neg :
    ∀ r ∈ sampleSubdivision,∃ u v : Nat,r = [(u,false),(v,false)] := by
  intro r hr
  simp only [sampleSubdivision,List.mem_append] at hr
  rcases hr with (fixed | edge) | edge
  · exact mapped_denial fixed
  · exact closing_denials edge
  · exact closing_denials edge

theorem raw_subdivided_clique_contraction_declines :
    run (GuardQuotient.table (rawQuery (sampleSubdivision ++ sampleRows)))
      (rawQuery (sampleSubdivision ++ sampleRows)).2.1 = none :=
  (compare_raw_sample sampleSubdivision sample_subdivision_neg).trans contraction_stops_at_subdivided_clique.2.2.2

end CanonicalResidual.ProjectionWidth.ChoicePair.WidthGraph.Examples
