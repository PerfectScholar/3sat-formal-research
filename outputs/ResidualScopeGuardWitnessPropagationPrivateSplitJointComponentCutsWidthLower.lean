import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsWidthBase
import ResidualSemanticSupportExpander

/-! The actual component solver's negative answers have small semantic width. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

open Cslib.Logic.PL Finset
open SemanticSupport

def RefutesAt (probe : Solver) (w : Nat) : Prop :=
  ∀ {f}, RowBound f 3 → probe f = some false → Derivation (ClauseInputs f) 2 w (clauseFact [])

private theorem both_reject {l r : Option Bool} (got : branchAnswer (l,r) = some false) :
    l = some false ∧ r = some false := by
  rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [branchAnswer]

theorem cut_refutation {probe : Solver} {w : Nat} (three : 3 ≤ w)
    (sound : RefutesAt probe w) {f : CNF Nat} {v : Nat}
    (width : RowBound f 3) (got : cut probe f v = some false) :
    Derivation (ClauseInputs f) 2 (w+1) (clauseFact []) := by
  obtain ⟨lo,hi⟩ := both_reject got
  have bound : RowBound f w := fun r used => (width r used).trans three
  exact combine_phases
    (guard_restrict bound v false (sound (restrict_bound width v false) lo))
    (guard_restrict bound v true (sound (restrict_bound width v true) hi))

theorem local_refutation {probe : Solver} {w : Nat} (three : 3 ≤ w) (sound : RefutesAt probe w) :
    RefutesAt (localCheck probe) (w+1) := by
  intro f width got
  cases h : base f with
  | none =>
    have picked : choose (alternatives probe f) = some false := by simpa [localCheck,h] using got
    cases hf : (alternatives probe f).find? Option.isSome with
    | none => simp [choose,hf] at picked
    | some a =>
      have bit : a = some false := by simpa [choose,hf] using picked
      subst a
      obtain ⟨v,_,tested⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      exact cut_refutation three sound width tested
  | some b =>
    have bit : b = false := by simpa [localCheck,h] using got
    subst b
    have leWidth := three.trans (Nat.le_succ w)
    exact transfer_rows leWidth (base_refutation width h)
      (row_input (fun r used => (width r used).trans leWidth))

private theorem slice_sub {f : CNF Nat} {b : GuardComponents.Block}
    (chosen : b ∈ GuardFactor.visibleBlocks f) : GuardFactor.slice b ⊆ f := by
  intro r used
  obtain ⟨tag,inBlock,rfl⟩ := List.mem_map.mp used
  have seen := List.mem_flatten.mpr ⟨b,chosen,inBlock⟩
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp ((GuardComponents.components_cover _).mem_iff.mp seen)
  exact (congrArg Prod.snd eq) ▸ hs

theorem factor_refutation {probe : Solver} {w : Nat} (three : 3 ≤ w) (sound : RefutesAt probe w) :
    RefutesAt (factor probe) w := by
  intro f width got
  let g := f.unitPropagate
  let reports := (GuardFactor.visibleBlocks g).map fun b => probe (GuardFactor.slice b)
  change GuardFactor.collect reports = some false at got
  have alive : reports.any (· == some false) = true := by
    by_contra no
    cases h : reports.all (· == some true) <;> simp [GuardFactor.collect,no,h] at got
  obtain ⟨answer,listed,denied⟩ := List.any_eq_true.mp alive
  obtain ⟨b,chosen,rfl⟩ := List.mem_map.mp listed
  have sub : GuardFactor.slice b ⊆ g := slice_sub chosen
  have small : RowBound g 3 := (propagate_rows width (row_input width)).1
  have expanded : RowBound f w := fun r used => (width r used).trans three
  have original := (propagate_rows expanded (row_input expanded)).2
  exact transfer_rows le_rfl (sound (fun r used => small r (sub used)) (beq_iff_eq.mp denied))
    (fun r used => original r (sub used))

theorem solve_refutation (k : Nat) : RefutesAt (solve k) (3+k) := by
  induction k with
  | zero => exact factor_refutation (by decide) (fun width got => base_refutation width got)
  | succ k ih => exact factor_refutation (by omega) (local_refutation (by omega) ih)

def pullLabels {E : Type} [DecidableEq E] (name : Nat → E) (p : Fact Nat) : Fact E where
  scope := p.scope.image name
  holds a := p.holds (a ∘ name)
  equalOn same := p.equalOn (fun v hv => same (name v) (mem_image.mpr ⟨v,hv,rfl⟩))

theorem labels_pull_derivation {E : Type} [DecidableEq E] (e : E ↪ Nat)
    (name : Nat → E) (back : Function.LeftInverse name e) {f : CNF E} {w : Nat}
    (width : RowBound f w) {p : Fact Nat} (proof : Derivation (ClauseInputs (f.relabel e)) 2 w p) :
    Derivation (ClauseInputs f) 2 w (pullLabels name p) := by
  induction proof with
  | input source size =>
    obtain ⟨r,hr,rfl⟩ := source
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    apply infer_one (card_image_le.trans size) (row_input width q hq)
    intro a holds
    change (q.relabel e).eval (a ∘ name) = true
    have roundtrip : ((a ∘ name) ∘ e) = a := funext fun v => congrArg a (back v)
    rwa [Clause.eval_relabel,roundtrip]
  | infer premises small fits _ valid ih =>
    refine .infer (premises.map (pullLabels name)) (by simpa using small)
      (card_image_le.trans fits) ?_ ?_
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact ih r hr
    · intro a good
      exact valid (a ∘ name) fun q hq => good (pullLabels name q) (List.mem_map_of_mem hq)

theorem expander_refutation_barrier (n : Nat) (large : 2 ≤ n) :
    ∃ bad : CNF Nat, ¬ bad.Satisfiable ∧ RowBound bad 3 ∧ bad.length ≤ n*2^120*120 ∧
      ∀ w, 3 ≤ w → Derivation (ClauseInputs bad) 2 w (clauseFact []) → n ≤ 2160000 * w := by
  obtain ⟨m,_,f,g,unsat,_,small,size,_,barrier⟩ := exists_ternary_pair n large
  let E := Fin m ⊕ (Nat × Nat)
  let label : E ↪ Nat := ⟨Encodable.encode,Encodable.encode_injective⟩
  let name (i : Nat) : E := (Encodable.decode i).getD (.inr (0,0))
  have back : Function.LeftInverse name label := by intro v; simp [name,label,Encodable.encodek]
  have width : RowBound f 3 := fun r hr => small r (List.mem_append_left g hr)
  have lifted : RowBound (f.relabel label) 3 := by
    intro r used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    simpa only [Clause.length_relabel] using width s hs
  refine ⟨f.relabel label,fun ok => unsat ((CNF.satisfiable_relabel label.injective f).mp ok),lifted,?_,?_⟩
  · simpa only [CNF.relabel,List.length_map] using size
  · intro w three proof
    have original := labels_pull_derivation label name back
      (fun r used => (width r used).trans three) proof
    have lower := barrier 2 w _ original (fun a => by simp [pullLabels,clauseFact])
    have scale : 1 ≤ 720000 * w := by omega
    simpa only [max_eq_right scale,Nat.reduceAdd,← Nat.mul_assoc,Nat.reduceMul] using lower

theorem expander_depth_barrier (n : Nat) (large : 2 ≤ n) :
    ∃ bad : CNF Nat, ¬ bad.Satisfiable ∧ RowBound bad 3 ∧ bad.length ≤ n*2^120*120 ∧
      ∀ k, solve k bad = some false → n ≤ 2160000 * (3+k) := by
  obtain ⟨bad,unsat,width,size,barrier⟩ := expander_refutation_barrier n large
  exact ⟨bad,unsat,width,size,fun k got => barrier (3+k) (Nat.le_add_right 3 k)
    (solve_refutation k width got)⟩

theorem expander_undecided (n : Nat) (large : 2 ≤ n) :
    ∃ bad : CNF Nat, ¬ bad.Satisfiable ∧ RowBound bad 3 ∧ bad.length ≤ n*2^120*120 ∧
      ∀ k, 2160000 * (3+k) < n → solve k bad = none := by
  obtain ⟨bad,unsat,width,size,barrier⟩ := expander_depth_barrier n large
  refine ⟨bad,unsat,width,size,fun k enough => ?_⟩
  cases got : solve k bad with
  | none => rfl
  | some bit =>
    cases bit with
    | false => exact (Nat.not_le_of_lt enough (barrier k got)).elim
    | true => exact (unsat ((solve_exact k got).mp rfl)).elim

theorem every_fixed_depth_incomplete (k : Nat) :
    ∃ bad : CNF Nat, RowBound bad 3 ∧ ¬ bad.Satisfiable ∧ solve k bad = none := by
  let n := 2160000 * (3+k) + 1
  obtain ⟨bad,unsat,width,_,miss⟩ := expander_undecided n (by dsimp [n]; omega)
  exact ⟨bad,width,unsat,miss k (Nat.lt_succ_self _)⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width
