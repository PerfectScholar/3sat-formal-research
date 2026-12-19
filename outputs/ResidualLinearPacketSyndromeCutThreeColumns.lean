import ResidualLinearPacketSyndromeCutThreeColours

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 3000000

def unitColumn {n : Nat} (i : Fin n) : BitString n := fun j => decide (j = i)

theorem unitColumn_injective (n : Nat) : Function.Injective (@unitColumn n) := by
  intro i j equal
  by_contra apart
  have hit := congrFun equal i
  simp [unitColumn,apart] at hit

structure UnitColumns {n : Nat} (es : List Edge) (cols : Edge → BitString n) where
  edge : Fin n → Edge
  present : ∀ i, edge i ∈ es
  reads : ∀ i, cols (edge i) = unitColumn i

namespace UnitColumns

variable {n : Nat} {es : List Edge} {cols : Edge → BitString n}

theorem injective (b : UnitColumns es cols) : Function.Injective b.edge := by
  intro i j eq
  apply unitColumn_injective n
  rw [← b.reads i,← b.reads j,eq]

def edges (b : UnitColumns es cols) : List Edge := List.ofFn b.edge

def rest (b : UnitColumns es cols) : List Edge := es.filter fun e => !b.edges.contains e

theorem mem_edges (b : UnitColumns es cols) (e : Edge) :
    e ∈ b.edges ↔ ∃ i : Fin n,b.edge i = e := by simp [edges]

theorem edge_mem (b : UnitColumns es cols) (i : Fin n) : b.edge i ∈ b.edges :=
  (b.mem_edges _).mpr ⟨i,rfl⟩

private theorem split_perm (b : UnitColumns es cols) (nd : es.Nodup) : (b.edges ++ b.rest).Perm es := by
  have distinct : b.edges.Nodup := (List.nodup_ofFn).mpr b.injective
  have picked : (es.filter b.edges.contains).Perm b.edges := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) distinct).mpr
    intro e
    simp only [List.mem_filter,List.contains_iff_mem,and_iff_right_iff_imp]
    rintro h
    obtain ⟨i,rfl⟩ := (b.mem_edges e).mp h
    exact b.present i
  exact (picked.append_right _).symm.trans (List.filter_append_perm _ _)

private theorem total_split (b : UnitColumns es cols) (nd : es.Nodup) (l : Labels) :
    total es cols l = total b.edges cols l + total b.rest cols l := by
  have eq := ((b.split_perm nd).map (fun e => l e • cols e)).sum_eq
  simpa only [total,List.map_append,List.sum_append] using eq.symm

theorem total_edges (b : UnitColumns es cols) (label : Labels) :
    total b.edges cols label = fun i => label (b.edge i) := by
  unfold total edges
  rw [List.map_ofFn,List.sum_ofFn]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [b.reads,unitColumn,Pi.smul_apply,← Bool.one_eq_true]
  · intro j _ different
    have compare : i ≠ j := different.symm
    simp [b.reads,unitColumn,Pi.smul_apply,compare,← Bool.zero_eq_false]
  · simp

private theorem total_false {rs : List Edge} (columns : Edge → BitString n) :
    total rs columns (fun _ => false) = 0 := by
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    change (false : Bool) • columns e + total rs columns (fun _ => false) = 0
    rw [ih,← Bool.zero_eq_false,zero_smul,add_zero]

private theorem total_unitLabel {rs : List Edge} (columns : Edge → BitString n) (nd : rs.Nodup)
    (d : Edge) : total rs columns (unitLabel d) = if d ∈ rs then columns d else 0 := by
  induction rs with
  | nil => simp [total]
  | cons e rs ih =>
    have parts := List.nodup_cons.mp nd
    change unitLabel d e • columns e + total rs columns (unitLabel d) = _
    rw [ih parts.2]
    by_cases same : e = d
    · subst e
      simp [unitLabel,parts.1,← Bool.one_eq_true]
    · have apart : d ≠ e := fun eq => same eq.symm
      simp [unitLabel,same,apart,← Bool.zero_eq_false]

theorem rest_linked (b : UnitColumns es cols) (nd : es.Nodup) (cut : Presents es cols) (i : Fin n) :
    Linked b.rest (b.edge i).1 (b.edge i).2 := by
  classical
  by_contra apart
  let p : Potential := fun v => decide (Linked b.rest (b.edge i).1 v)
  have inactive (e : Edge) (used : e ∈ b.rest) : edgeBit p e = false := by
    have path : Linked b.rest e.1 e.2 := Relation.EqvGen.rel _ _ used
    have eq : Linked b.rest (b.edge i).1 e.1 ↔ Linked b.rest (b.edge i).1 e.2 :=
      ⟨fun h => .trans _ _ _ h path,fun h => .trans _ _ _ h (.symm _ _ path)⟩
    simp [edgeBit,p,eq]
  have active : edgeBit p (b.edge i) = true := by
    have here : Linked b.rest (b.edge i).1 (b.edge i).1 := Relation.EqvGen.refl _
    simp [edgeBit,p,here,apart]
  have sum := (cut (edgeBit p)).mpr ⟨p,fun _ _ => rfl⟩
  rw [b.total_split nd,b.total_edges,total_congr inactive,total_false,add_zero] at sum
  exact Bool.noConfusion (active.symm.trans (congrFun sum i))

theorem potential_for_rest (b : UnitColumns es cols) (nd : es.Nodup) (cut : Presents es cols)
    {d : Edge} (used : d ∈ b.rest) :
    ∃ p : Potential, Realizes b.rest (unitLabel d) p ∧ ∀ i,edgeBit p (b.edge i) = cols d i := by
  classical
  let label (e : Edge) : Bool := if h : ∃ i : Fin n,b.edge i = e then cols d h.choose else unitLabel d e
  have onBasis (i : Fin n) : label (b.edge i) = cols d i := by
    have mem : ∃ j : Fin n,b.edge j = b.edge i := ⟨i,rfl⟩
    change (if h : ∃ j : Fin n,b.edge j = b.edge i then cols d h.choose else unitLabel d (b.edge i)) =
      cols d i
    rw [dite_eq_left mem,b.injective mem.choose_spec]
  have onRest (e : Edge) (seen : e ∈ b.rest) : label e = unitLabel d e := by
    have absent : ¬ ∃ j : Fin n,b.edge j = e := by
      intro owns
      have check := (List.mem_filter.mp seen).2
      rw [List.contains_iff_mem.mpr ((b.mem_edges e).mpr owns)] at check
      contradiction
    change (if h : ∃ j : Fin n,b.edge j = e then cols d h.choose else unitLabel d e) = _
    rw [dite_eq_right absent]
  have rND : b.rest.Nodup := nd.filter _
  have sum : total es cols label = 0 := by
    rw [b.total_split nd,b.total_edges,total_congr onRest,total_unitLabel cols rND d,ite_eq_left used]
    have eq : (fun i => label (b.edge i)) = cols d := funext onBasis
    rw [eq]
    funext i
    change cols d i + cols d i = (0 : Bool)
    cases cols d i <;> rfl
  obtain ⟨p,realized⟩ := (cut label).mp sum
  refine ⟨p,fun e he => (realized e (List.mem_filter.mp he).1).trans (onRest e he),?_⟩
  exact fun i => (realized _ (b.present i)).trans (onBasis i)

end UnitColumns

theorem no_full_three_profile {n : Nat} {es : List Edge} {cols : Edge → BitString n}
    (distinct : es.Nodup) (cut : Presents es cols) (basis : UnitColumns es cols)
    {d₀ d₁ d₂ : Edge} (h₀ : d₀ ∈ basis.rest) (h₁ : d₁ ∈ basis.rest) (h₂ : d₂ ∈ basis.rest)
    (apart₀₁ : d₀ ≠ d₁) (apart₀₂ : d₀ ≠ d₂) (apart₁₂ : d₁ ≠ d₂) :
    ∃ d : ThreeColours.Colour, d ≠ ThreeColours.zero ∧ ∀ i : Fin n,
      (cols d₀ i,cols d₁ i,cols d₂ i) ≠ d := by
  classical
  obtain ⟨p₀,r₀,b₀⟩ := basis.potential_for_rest distinct cut h₀
  obtain ⟨p₁,r₁,b₁⟩ := basis.potential_for_rest distinct cut h₁
  obtain ⟨p₂,r₂,b₂⟩ := basis.potential_for_rest distinct cut h₂
  let raw : Nat → ThreeColours.Colour := fun v => (p₀ v,p₁ v,p₂ v)
  let colour := fun v => ThreeColours.difference (raw v) (raw d₀.1)
  have sig (e : Edge) : ThreeColours.difference (colour e.1) (colour e.2) =
      (edgeBit p₀ e,edgeBit p₁ e,edgeBit p₂ e) := ThreeColours.translation_preserves ..
  have onRest (e : Edge) (he : e ∈ basis.rest) :
      ThreeColours.difference (colour e.1) (colour e.2) =
        (unitLabel d₀ e,unitLabel d₁ e,unitLabel d₂ e) := by
    rw [sig,r₀ e he,r₁ e he,r₂ e he]
  let classes := ThreeColours.components (colour d₁.1) (colour d₂.1)
  have joins (e : Edge) (he : e ∈ basis.rest) : classes (colour e.1) = classes (colour e.2) := by
    have bits := onRest e he
    by_cases h0 : e = d₀
    · subst e
      have fromZero : colour d₀.1 = ThreeColours.zero := ThreeColours.difference_self _
      have delta : ThreeColours.difference (colour d₀.1) (colour d₀.2) = ThreeColours.first := by
        simpa [unitLabel,apart₀₁,apart₀₂,ThreeColours.first] using bits
      have toFirst := ThreeColours.right_eq_of_difference delta
      rw [fromZero] at toFirst
      change colour d₀.2 = ThreeColours.first at toFirst
      rw [fromZero,toFirst]
      exact ThreeColours.first_joined ..
    by_cases h1 : e = d₁
    · subst e
      have delta : ThreeColours.difference (colour d₁.1) (colour d₁.2) = ThreeColours.second := by
        simpa [unitLabel,apart₀₁.symm,apart₁₂,ThreeColours.second] using bits
      rw [ThreeColours.right_eq_of_difference delta]
      exact ThreeColours.second_joined ..
    by_cases h2 : e = d₂
    · subst e
      have delta : ThreeColours.difference (colour d₂.1) (colour d₂.2) = ThreeColours.third := by
        simpa [unitLabel,apart₀₂.symm,apart₁₂.symm,ThreeColours.third] using bits
      rw [ThreeColours.right_eq_of_difference delta]
      exact ThreeColours.third_joined ..
    have delta : ThreeColours.difference (colour e.1) (colour e.2) = ThreeColours.zero := by
      simpa [unitLabel,h0,h1,h2,ThreeColours.zero] using bits
    rw [ThreeColours.right_eq_of_difference delta,ThreeColours.difference_right_zero]
  have pathEq {x y : Nat} (path : Linked basis.rest x y) : classes (colour x) = classes (colour y) := by
    induction path with
    | rel x y used => exact joins (x,y) used
    | refl => rfl
    | symm x y _ h => exact h.symm
    | trans x y z _ _ a b => exact a.trans b
  obtain ⟨missing,notZero,gap⟩ := ThreeColours.no_seven (colour d₁.1) (colour d₂.1)
  refine ⟨missing,notZero,fun i => ?_⟩
  have same := pathEq (basis.rest_linked distinct cut i)
  have no := gap _ _ same
  rwa [sig,b₀ i,b₁ i,b₂ i] at no

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
