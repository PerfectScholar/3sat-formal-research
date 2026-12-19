import ResidualPhaseChoiceFunctionalContract

/-! Three locally indistinguishable types of complete four-menu graph.
Each domain has three choices and each pair of domains has a support. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FunctionalContract.Controls

open Cslib.Logic.PL

private def colors : Clause Nat := [(0,true),(1,true),(2,true)]
private def vertices : List Domain := [(colors,0),(colors,1),(colors,2),(colors,3)]

private def relation (positiveShift : Bool) (unequal : Bool) (a b : Choice) : Bool :=
  if a.1 = b.1 then true else if unequal then a.2.1 != b.2.1 else
    if positiveShift && a.1 == 0 && b.1 == 2 then b.2.1 == (a.2.1 + 1) % 3 else
    if positiveShift && a.1 == 2 && b.1 == 0 then a.2.1 == (b.2.1 + 1) % 3 else
    a.2.1 == b.2.1

def exampleState (positiveShift unequal : Bool) : State :=
  let pool := options vertices
  (vertices,pool.flatMap fun a => (pool.filter (relation positiveShift unequal a)).map (a,·))

private theorem unique (shift unequal : Bool) : Unique (exampleState shift unequal) := by
  change [0,1,2,3].Nodup
  decide

theorem all_pairs_supported (shift unequal : Bool) :
    let s := exampleState shift unequal
    s.1.all (fun p => s.1.all (fun q => p.1.any (fun a =>
      q.1.any (fun b => allowed s.2 (offer p a) (offer q b))))) = true := by
  cases shift <;> cases unequal <;> decide +kernel

theorem all_degree_three (shift unequal : Bool) :
    let s := exampleState shift unequal
    s.1.all (fun r => decide ((neighbors s.2 r (others s.1 r)).length = 3)) = true := by
  cases shift <;> cases unequal <;> decide +kernel

theorem degree_two_declines (shift unequal : Bool) :
    decideResidual (ChoicePair.sweep (exampleState shift unequal)) = none := by
  cases shift <;> cases unequal <;> decide +kernel

theorem consistent_result :
    decideResidual (FunctionalContract.sweep (exampleState false false)) = some false := by
  decide +kernel

theorem shifted_result :
    decideResidual (FunctionalContract.sweep (exampleState true false)) = some true := by
  decide +kernel

theorem nonfunctional_declines :
    decideResidual (FunctionalContract.sweep (exampleState false true)) = none := by
  decide +kernel

theorem shifted_obstruction_exact :
    Model (exampleState false false) ∧ ¬ Model (exampleState true false) := by
  refine ⟨?_,?_⟩
  · by_contra bad
    exact Bool.false_ne_true ((residual_exact consistent_result).mpr (bad ∘ (sweep_exact (unique ..)).mp))
  · exact (residual_exact shifted_result).mp rfl ∘ (sweep_exact (unique ..)).mpr

theorem nonfunctional_unsatisfiable : ¬ Model (exampleState false true) := by
  rintro ⟨w,listed,linked⟩
  have rows (i : Nat) (hi : i < 4) : (colors,i) ∈ (exampleState false true).1 := by
    change (colors,i) ∈ vertices
    simp only [vertices,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,true_and]
    omega
  have upper (i : Nat) (hi : i < 4) : (w i).1 < 3 := by
    have present : w i ∈ colors := listed _ (rows i hi)
    simp [colors] at present
    rcases present with eq | eq | eq <;> simp [eq]
  have diff (i j : Nat) (hi : i < 4) (hj : j < 4) (neq : i ≠ j) : (w i).1 ≠ (w j).1 := by
    have kept := linked _ (rows i hi) _ (rows j hj) neq
    obtain ⟨present,_⟩ := Bool.and_eq_true_iff.mp kept
    obtain ⟨a,_,pair⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp present)
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp pair
    have allowedPair := (List.mem_filter.mp hb).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa [relation,offer,neq] using allowedPair
  have h0 := upper 0 (by decide)
  have h1 := upper 1 (by decide)
  have h2 := upper 2 (by decide)
  have h3 := upper 3 (by decide)
  have h01 := diff 0 1 (by decide) (by decide) (by decide)
  have h02 := diff 0 2 (by decide) (by decide) (by decide)
  have h03 := diff 0 3 (by decide) (by decide) (by decide)
  have h12 := diff 1 2 (by decide) (by decide) (by decide)
  have h13 := diff 1 3 (by decide) (by decide) (by decide)
  have h23 := diff 2 3 (by decide) (by decide) (by decide)
  omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FunctionalContract.Controls
