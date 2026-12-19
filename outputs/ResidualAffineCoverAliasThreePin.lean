import ResidualAffineCoverAliasQuietCofactorTriangle

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 7500
set_option maxHeartbeats 950000

theorem short_view_fixed {f : CNF Nat} {l : Literal Nat} {b : Bool} (seen : l.1 ∈ f.vars)
    (has : (SourceTorso.binaryRows f).Satisfiable)
    (forced : ∀ a,(SourceTorso.binaryRows f).eval a = true → a l.1 = b) :
    (Backbone.view (table f,l)).1.isSome = true := by
  have listed : l.1 ∈ (scope f).2 :=
    (List.perm_insertionSort ..).mem_iff.mpr (CNF.mem_distinctVars.mpr seen)
  have small : ∀ r ∈ SourceTorso.binaryRows f,r.length ≤ 2 := fun r hr => (SourceTorso.mem_binary.mp hr).2
  have datum : (Backbone.lookup (table f,l.1)).1 = some b := by
    unfold table
    rw [lookup_entry _ listed]
    exact (Backbone.choose_fixed_exact small has (ordered f) l.1 b).mpr forced
  change ((Backbone.lookup (table f,l.1)).1.map (· == l.2)).isSome = true
  rw [datum]
  rfl

theorem quotient_binary_of_fixed {f : CNF Nat}
    (ready : ∀ r ∈ f,r.length ≤ 2 ∨ (r.length = 3 ∧
      ∃ l ∈ r,(Backbone.view (table f,l)).1.isSome = true)) :
    ∀ r ∈ quotient f,r.length ≤ 2 := by
  intro r used
  obtain ⟨parent,hr,written⟩ := List.mem_filterMap.mp (List.mem_filter.mp used).1
  let views := parent.map fun l => Backbone.view (table f,l)
  let retained := views.filter fun v => !v.1.isSome
  change Backbone.residual views = some r at written
  have same : r = (retained.map Prod.snd).dedup := by
    unfold Backbone.residual at written
    split at written
    · contradiction
    · exact (Option.some.inj written).symm
  have size : retained.length ≤ 2 := by
    rcases ready parent hr with small | ⟨three,l,hl,fixed⟩
    · exact (List.length_filter_le _ _).trans (by simpa only [views,List.length_map] using small)
    · have witness : retained.length < views.length :=
        List.length_filter_lt_length_iff_exists.mpr
          ⟨Backbone.view (table f,l),List.mem_map_of_mem hl,by simp [fixed]⟩
      simp only [views,List.length_map,three] at witness
      omega
  rw [same]
  exact (List.dedup_sublist _).length_le.trans (by simpa using size)

private theorem iterate_keeps_binary {g : CNF Nat} (n : Nat) (short : ∀ r ∈ g,r.length ≤ 2) :
    ∀ r ∈ quotient^[n] g,r.length ≤ 2 := by
  induction n with
  | zero => exact short
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact quotient_binary_of_fixed fun r hr => Or.inl (ih r hr)

theorem trial_exact_of_one_binary {f : CNF Nat} {pins : Clause Nat}
    (short : ∀ r ∈ quotient (f.restrictList pins),r.length ≤ 2) :
    trial (f,pins) = true ↔ ¬ (f.restrictList pins).Satisfiable := by
  let g := f.restrictList pins
  have fits : ∀ r ∈ LinearFuel.close g,r.length ≤ 2 := by
    rw [LinearFuel.close,(rounds g _).2,LinearFuel.quota,Function.iterate_succ_apply]
    exact iterate_keeps_binary _ short
  have same : SourceTorso.binaryRows (LinearFuel.close g) = LinearFuel.close g :=
    List.filter_eq_self.mpr fun r hr => decide_eq_true (fits r hr)
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close g))) = true ↔ ¬ g.Satisfiable
  rw [same,Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr ((TwoSAT.solve_eq_true_iff _).trans ((and_iff_right fits).trans (LinearFuel.close_exact g)))

theorem learned_clause {f : CNF Nat} {pins : Clause Nat} (distinct : (pins.map Prod.fst).Nodup)
    (blocked : trial (f,pins) = true) {a : Nat → Bool} (valid : f.eval a = true) :
    Clause.eval a (pins.map Std.Sat.Literal.negate) = true := by
  by_contra notTrue
  apply trial_sound blocked
  apply (CNF.satisfiable_restrictList_iff f distinct).mpr
  refine ⟨a,fun l present => ?_,valid⟩
  have fails : ¬ Literal.eval a (Std.Sat.Literal.negate l) = true := by
    intro value
    apply notTrue
    exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem present,value⟩
  rcases l with ⟨v,b⟩
  cases b <;> cases hb : a v <;> simp [Std.Sat.Literal.negate,Literal.eval,hb] at fails ⊢

private theorem absent_above {f : CNF Nat} {v : Nat} (big : f.vars.toFinset.sup id < v) : v ∉ f.vars := by
  intro used
  have bound : v ≤ f.vars.toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr used)
  omega

theorem two_or_fewer_silent {f : CNF Nat} (quiet : Silent f) {pins : Clause Nat}
    (few : pins.length ≤ 2) (distinct : (pins.map Prod.fst).Nodup) : trial (f,pins) = false := by
  cases pins with
  | nil =>
    let k := f.vars.toFinset.sup id + 1
    have fresh : k ∉ f.vars := absent_above (by dsimp [k]; omega)
    have freshNext : k+1 ∉ f.vars := absent_above (by dsimp [k]; omega)
    have padded := quiet k (k+1) (by omega) false false
    simpa only [trial,CNF.restrictList_cons,CNF.restrictList_nil,
      CNF.restrict_eq_self_of_notMem_vars fresh,CNF.restrict_eq_self_of_notMem_vars freshNext] using padded
  | cons first rest =>
    obtain ⟨u,a⟩ := first
    cases rest with
    | nil =>
      let g := f.restrict u a
      let k := max (g.vars.toFinset.sup id) u + 1
      have fresh : k ∉ g.vars := absent_above (by dsimp [k]; omega)
      have apart : u ≠ k := by dsimp [k]; omega
      have padded := quiet u k apart a false
      change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close (g.restrict k false)))) = false at padded
      rw [CNF.restrict_eq_self_of_notMem_vars fresh] at padded
      exact padded
    | cons second tail =>
      have empty : tail = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at few
        omega
      subst tail
      obtain ⟨v,b⟩ := second
      have apart : u ≠ v := by simpa using distinct
      exact quiet u v apart a b

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin
