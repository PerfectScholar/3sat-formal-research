import ResidualColourTwoPortFlexible
import ResidualColourOnePortPeelRun

namespace CanonicalResidual.ColourApexFold.SequentialPeel

open TwoPortProjection.Discovery (run_names_sublist)

theorem loopless_of_colourable {g : Graph} (valid : Colourable g 3) : DiamondReduction.looped g = false := by
  obtain ⟨paint,proper⟩ := valid
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x,hx,edge⟩ := List.any_eq_true.mp yes
  exact proper x hx x hx edge rfl

theorem colourable_of_two_names {g : Graph} (small : g.1.dedup.length ≤ 2)
    (loopless : DiamondReduction.looped g = false) : Colourable g 3 := by
  have distinct {x y : Nat} (hx : x ∈ g.1) (edge : adjacent g x y = true) : x ≠ y := by
    rintro rfl
    have loop : DiamondReduction.looped g = true := List.any_eq_true.mpr ⟨x,hx,edge⟩
    exact Bool.false_ne_true (loopless.symm.trans loop)
  cases names : g.1.dedup with
  | nil =>
    refine ⟨fun _ => 0,fun x hx _ _ _ => ?_⟩
    have listed := List.mem_dedup.mpr hx
    rw [names] at listed
    exact (List.not_mem_nil listed).elim
  | cons a tail =>
    by_cases empty : tail = []
    · refine ⟨fun _ => 0,fun x hx y hy edge _ => ?_⟩
      have xLabel : x = a := by simpa [names,empty] using (List.mem_dedup (l := g.1)).mpr hx
      have yLabel : y = a := by simpa [names,empty] using (List.mem_dedup (l := g.1)).mpr hy
      exact distinct hx edge (xLabel.trans yLabel.symm)
    · obtain ⟨b,rest,shape⟩ : ∃ b rest,tail = b::rest := by
        cases tail with
        | nil => exact (empty rfl).elim
        | cons b rest => exact ⟨b,rest,rfl⟩
      rw [names,shape] at small
      have restNil : rest = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at small
        omega
      have classes {x : Nat} (used : x ∈ g.1) : x = a ∨ x = b := by
        simpa [names,shape,restNil] using (List.mem_dedup (l := g.1)).mpr used
      let paint (x : Nat) : Fin 3 := if x = a then 0 else 1
      refine ⟨paint,?_⟩
      intro x hx y hy edge
      have ne := distinct hx edge
      rcases classes hx with rfl | xb <;> rcases classes hy with rfl | yb
      · exact (ne rfl).elim
      · simp [paint,ne.symm]
      · simp [paint,ne]
      · exact (ne (xb.trans yb.symm)).elim

def emptyGraph : Graph := ([],[])

theorem empty_colourable : Colourable emptyGraph 3 :=
  ⟨fun _ => 0,fun _ hx _ _ _ => (List.not_mem_nil hx).elim⟩

def smallGraph (g : Graph) : Bool := decide (g.1.dedup.length ≤ 2)

def finish (g : Graph) : Option Graph :=
  if smallGraph g then
    if DiamondReduction.looped g then none else some emptyGraph
  else some g

theorem finish_exact (g : Graph) : PairQuotient.Feasible (finish g) ↔ Colourable g 3 := by
  unfold finish
  by_cases small : smallGraph g = true
  · rw [ite_eq_left small]
    by_cases loop : DiamondReduction.looped g = true
    · rw [ite_eq_left loop]
      exact ⟨False.elim,fun fit => Bool.false_ne_true ((loopless_of_colourable fit).symm.trans loop)⟩
    · rw [ite_eq_right loop]
      exact ⟨fun _ => colourable_of_two_names (of_decide_eq_true small) (Bool.eq_false_iff.mpr loop),
        fun _ => empty_colourable⟩
  · rw [ite_eq_right small]
    rfl

def run (cap : Nat) (g : Graph) : Option Graph :=
  (TwoPortProjection.Discovery.run cap (OnePortPeel.run g)).bind finish

theorem run_exact (cap : Nat) (g : Graph) : PairQuotient.Feasible (run cap g) ↔ Colourable g 3 := by
  have route := (TwoPortProjection.Discovery.run_exact cap (OnePortPeel.run g)).trans (OnePortPeel.run_exact g)
  cases state : TwoPortProjection.Discovery.run cap (OnePortPeel.run g) with
  | none => simpa only [run,state,Option.bind_none] using route
  | some h =>
    rw [state] at route
    simpa only [run,state,Option.bind_some] using (finish_exact h).trans route

theorem run_nonterminal {cap : Nat} {g h : Graph} (found : run cap g = some h) (nonempty : h ≠ emptyGraph) :
    TwoPortProjection.Discovery.run cap (OnePortPeel.run g) = some h ∧ 2 < h.1.dedup.length := by
  unfold run at found
  cases state : TwoPortProjection.Discovery.run cap (OnePortPeel.run g) with
  | none => simp [state] at found
  | some next =>
    have output : finish next = some h := by simpa only [state,Option.bind_some] using found
    by_cases small : next.1.dedup.length ≤ 2
    · cases looped : DiamondReduction.looped next <;> simp [finish,smallGraph,small,looped] at output
      exact (nonempty output.symm).elim
    · have same : next = h := by simpa [finish,smallGraph,small] using output
      subst h
      exact ⟨rfl,Nat.lt_of_not_ge small⟩

end CanonicalResidual.ColourApexFold.SequentialPeel
