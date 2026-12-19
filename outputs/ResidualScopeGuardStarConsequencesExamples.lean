import ResidualScopeGuardStarConsequencesNative
import ResidualContextualBinaryLocal
import ResidualContextualBinaryRun

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.Examples

open Cslib.Logic.PL Cslib.Complexity
open ContextualBinaryPivot (Local LocalProjection)

abbrev V := Fin 6

def raw : CNF V := [
  [(0,true),(2,false),(3,false)],
  [(0,false),(1,true),(2,false)],
  [(1,true),(3,false),(5,false)],
  [(1,true),(2,true),(5,true)],
  [(0,true),(2,true),(4,true)],
  [(0,true),(2,true),(5,false)],
  [(2,false),(3,true),(4,false)],
  [(0,false),(1,false),(4,true)],
  [(1,false),(2,true),(5,true)],
  [(0,false),(1,false),(5,true)],
  [(0,true),(1,false),(3,true)],
  [(0,false),(2,true),(3,false)],
  [(1,true),(4,true),(5,false)],
  [(0,false),(4,false),(5,false)],
  [(1,true),(3,true),(5,true)],
  [(1,true),(2,false),(5,false)]]

def input : CNF Nat := raw.relabel Fin.val

private def touches (i : V) (r : Clause V) : Bool := r.any fun l => l.1 == i

private def localCheck (i : V) (a : V → Bool) : Bool :=
  raw.all fun r => !touches i r || r.eval a

private theorem touches_exact (i : V) (r : Clause V) :
    touches i r = true ↔ ContextualBinaryPivot.Incident i r := by
  simp [touches,ContextualBinaryPivot.Incident,List.any_eq_true]

private theorem localCheck_exact (i : V) (a : V → Bool) :
    localCheck i a = true ↔ Local raw i a := by
  constructor
  · intro h r hr found
    have val := List.all_eq_true.mp h r hr
    have flag := (touches_exact i r).mpr found
    simpa [flag] using val
  · intro h
    apply List.all_eq_true.mpr
    intro r hr
    cases hit : touches i r
    · simp
    · have yes := h r hr ((touches_exact i r).mp hit)
      simp [yes]

private def samples : List ((Nat × Bool) × (Nat × Bool) × (Nat × Bool)) := [
  ((16,true),(32,true),(52,false)),
  ((12,true),(48,false),(53,true)),
  ((0,true),(3,true),(33,false)),
  ((0,true),(3,false),(5,true)),
  ((0,true),(38,false),(44,true)),
  ((3,true),(22,true),(29,false))]

private def sample (i : V) := samples.getD i.val ((0,false),(0,false),(0,false))

private def word (n : Nat) : V → Bool := fun i => n.testBit i.val

private def one (i : V) := word (sample i).1.1
private def two (i : V) := word (sample i).2.1.1
private def three (i : V) := word (sample i).2.2.1

private def med {A : Type} (a b c : A → Bool) (v : A) : Bool :=
  BoundaryStates.majority (a v) (b v) (c v)

private theorem sample_check : ∀ i : V,
    localCheck i (Function.update (one i) i (sample i).1.2) = true ∧
    localCheck i (Function.update (two i) i (sample i).2.1.2) = true ∧
    localCheck i (Function.update (three i) i (sample i).2.2.2) = true ∧
    localCheck i (Function.update (med (one i) (two i) (three i)) i false) = false ∧
    localCheck i (Function.update (med (one i) (two i) (three i)) i true) = false := by decide +kernel

private noncomputable def lift (a : V → Bool) : Nat → Bool := Function.extend Fin.val a (fun _ => false)

@[simp] private theorem lift_at (a : V → Bool) (i : V) : lift a i.val = a i :=
  congrFun (Function.extend_comp Fin.val_injective _ _) i

private theorem update_lift (a : V → Bool) (i : V) (b : Bool) :
    Function.update (lift a) i.val b ∘ Fin.val = Function.update a i b := by
  funext j
  by_cases same : j = i
  · subst j
    simp
  · have apart : j.val ≠ i.val := fun eq => same (Fin.ext eq)
    simp [Function.comp_apply,Function.update_of_ne,apart,same]

private theorem lift_accept {i : V} {a : V → Bool} {b : Bool}
    (found : localCheck i (Function.update a i b) = true) : LocalProjection input i.val (lift a) := by
  refine ⟨b,?_⟩
  apply (ContextualBinaryPivot.local_rel Fin.val_injective _ _ _).mpr
  rw [update_lift]
  exact (localCheck_exact ..).mp found

private theorem med_declines (i : V) :
    ¬ LocalProjection input i.val (med (lift (one i)) (lift (two i)) (lift (three i))) := by
  rintro ⟨b,model⟩
  have h := (ContextualBinaryPivot.local_rel Fin.val_injective _ _ _).mp model
  have votes : Function.update (med (lift (one i)) (lift (two i)) (lift (three i))) i.val b ∘ Fin.val =
      Function.update (med (one i) (two i) (three i)) i b := by
    funext j
    by_cases same : j = i
    · subst j
      simp
    · have apart : j.val ≠ i.val := fun eq => same (Fin.ext eq)
      simp [Function.comp_apply,Function.update_of_ne,apart,same,med]
  rw [votes] at h
  have test := (localCheck_exact ..).mpr h
  cases b
  · rw [(sample_check i).2.2.2.1] at test
    contradiction
  · rw [(sample_check i).2.2.2.2] at test
    contradiction

private theorem input_three : ∀ r ∈ input, r.length = 3 := by decide +kernel
private theorem uses (i : V) : i.val ∈ input.distinctVars := by
  have all : ∀ j : V, j.val ∈ input.distinctVars := by decide +kernel
  exact all i

attribute [local irreducible] grow closure solve ContextualBinaryPivot.summary

theorem exact_pivot_declines (i : V) : ContextualBinaryPivot.summary (input,i.val) = none := by
  cases answer : ContextualBinaryPivot.summary (input,i.val) with
  | none => rfl
  | some g =>
    have narrow := ContextualBinaryPivot.summary_shape answer
    have checked : JointPhaseHull.checked (ContextualBinaryPivot.phases (input,i.val)) = some g := by
      simpa only [ContextualBinaryPivot.summary] using answer
    have exactView (a : Nat → Bool) : g.eval a = true ↔ LocalProjection input i.val a :=
      (JointPhaseHull.checked_exact checked a).trans (ContextualBinaryPivot.phases_local_projection input_three a)
    have first := (exactView _).mpr (lift_accept (sample_check i).1)
    have second := (exactView _).mpr (lift_accept (sample_check i).2.1)
    have third := (exactView _).mpr (lift_accept (sample_check i).2.2.1)
    have major := BinaryCoreSummary.widthTwo_majority g narrow _ _ _ first second third
    exact (med_declines i ((exactView _).mp major)).elim

theorem old_no_pivot : ContextualBinaryPivot.pick input = none := by
  apply List.find?_eq_none.mpr
  intro v hv
  have inside : ∀ w ∈ input.distinctVars, w < 6 := by decide +kernel
  have closed := exact_pivot_declines (⟨v,inside v hv⟩ : V)
  change ContextualBinaryPivot.summary (input,v) = none at closed
  simp [closed]

def evidence : List (V × Clause V) := [
  (0,[(3,false),(4,true)]),
  (1,[(0,false),(5,true)]),
  (1,[(3,true),(4,true)]),
  (2,[(0,true),(4,false)]),
  (4,[(0,false),(5,false)])]

def learned : CNF Nat := evidence.map fun p => p.2.relabel Fin.val

private theorem finite_evidence :
    ∀ p ∈ evidence, ∀ a : V → Bool, localCheck p.1 a = true → p.2.eval a = true := by decide +kernel

private theorem names_evidence :
    ∀ p ∈ evidence, (p.2.relabel Fin.val).length ≤ 2 ∧
      (∀ l ∈ p.2.relabel Fin.val, l.1 ∈ input.distinctVars) ∧
      CommonPivot.touches p.1.val (p.2.relabel Fin.val) = false := by decide +kernel

private theorem star_local (i : V) (a : Nat → Bool)
    (sat : (Discovered.star input i.val).eval a = true) : Local raw i (a ∘ Fin.val) := by
  apply (ContextualBinaryPivot.local_rel Fin.val_injective _ _ _).mp
  intro r hr atI
  have size := input_three r hr
  have inLong : r ∈ Discovered.pending input := List.mem_filter.mpr
    ⟨hr,by simp [LocalBinary.isBinary,size]⟩
  have incident := (CommonPivot.touches_iff ..).mpr atI
  exact (CNF.eval_eq_true_iff ..).mp sat r (List.mem_filter.mpr ⟨inLong,incident⟩)

theorem first_round_keeps : learned ⊆ rounds (setup input) 1 := by
  intro r hr
  obtain ⟨p,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨small,labels,away⟩ := names_evidence p used
  change p.2.relabel Fin.val ∈ grow (setup input) []
  apply (grow_mem (f := input) (l := []) (fun r hr => (input_three r hr).le) (fun _ h => (List.not_mem_nil h).elim) _).mpr
  refine ⟨(catalog_mem ..).mpr ⟨small,labels⟩,Or.inr ⟨p.1.val,uses p.1,away,?_⟩⟩
  intro a _ sat
  rw [Clause.eval_relabel]
  exact finite_evidence p used (a ∘ Fin.val) ((localCheck_exact ..).mpr (star_local p.1 a sat))

theorem learned_refutes : ¬ learned.Satisfiable := by
  have finite : ∀ a : V → Bool, CNF.eval a (evidence.map Prod.snd) = false := by decide +kernel
  rintro ⟨a,model⟩
  have relation : learned = CNF.relabel Fin.val (evidence.map Prod.snd) := by
    simp [learned,CNF.relabel,List.map_map,Function.comp_def]
  rw [relation,CNF.eval_relabel,finite] at model
  contradiction

theorem new_decides : solve input = some false := by
  have nonempty : ([] : Clause Nat) ∈ catalog input := (catalog_mem ..).mpr
    ⟨by decide,fun _ missed => (List.not_mem_nil missed).elim⟩
  have enough : 1 ≤ (catalog input).length := List.length_pos_of_mem nonempty
  have keep : learned ⊆ closure input := by
    unfold closure
    intro r hr
    have seen : r ∈ rounds (setup input) 1 := first_round_keeps hr
    exact rounds_increasing (setup input) (i := 1) (j := (catalog input).length) enough seen
  have fail : TwoSAT.solve (Discovered.base input ++ closure input) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    apply learned_refutes
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_right _ (keep hr))
  have shape : widthCheck input = true := by decide +kernel
  simp [solve,shape,finish,fail]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.Examples
