import ResidualScopeGuardMatchingTwoChains
import ResidualPhaseNarrowAffine
import ResidualConsequenceClosure

/-! Share the width-three resolvents until stabilization; pass only binary facts to the chain solver. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardResolutionChains

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.NarrowAffine (narrow narrow_sound narrow_mem pairRows_mem resolved)
open ConsequenceClosure (shortWords signedNames mem_shortWords signedNames_mem)

abbrev Query := CNF Nat × CNF Nat

def prepare (f : CNF Nat) : Query := (f,shortWords (signedNames f.distinctVars) 3)

def step (p : Query) (old : CNF Nat) : CNF Nat :=
  let available := old ++ narrow (p.1 ++ old)
  p.2.filter available.contains

def atRound (p : Query) (i : Nat) : CNF Nat := (step p)^[i] []

def settle (p : Query) : Nat → CNF Nat → CNF Nat
  | 0, old => old
  | n+1, old =>
    let next := step p old
    if next == old then old else settle p n next

def close (p : Query) : CNF Nat := settle p p.2.length []

def strengthen (f : CNF Nat) : CNF Nat := f ++ (close (prepare f)).filter GuardFactor.short

def solve (f : CNF Nat) : Option Bool := GuardMatchingTwoChains.solve (strengthen f)

theorem candidate_count (f : CNF Nat) : (prepare f).2.length =
    1 + 2*f.distinctVars.length + (2*f.distinctVars.length)^2 + (2*f.distinctVars.length)^3 := by
  change (shortWords (signedNames f.distinctVars) 3).length = _
  rw [ConsequenceClosure.length_shortWords_succ,ConsequenceClosure.length_shortWords_succ,
    ConsequenceClosure.length_shortWords_succ]
  have names : (signedNames f.distinctVars).length = 2*f.distinctVars.length := by
    simp [signedNames,List.length_flatMap,Nat.mul_comm]
  rw [names]
  simp only [shortWords,List.length_cons,List.length_nil,Nat.reduceAdd]
  ring

theorem settle_eq (p : Query) (n : Nat) (old : CNF Nat) : settle p n old = (step p)^[n] old := by
  induction n generalizing old with
  | zero => rfl
  | succ n ih =>
    rw [settle,Function.iterate_succ_apply]
    split
    · rename_i same
      have fixed : step p old = old := beq_iff_eq.mp same
      rw [fixed,Function.iterate_fixed fixed]
    · exact ih _

theorem step_sublist (p : Query) (old : CNF Nat) : (step p old).Sublist p.2 := List.filter_sublist

theorem step_keeps (p : Query) {old : CNF Nat} (inside : old.Sublist p.2) : old.Sublist (step p old) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨old,inside,(List.filter_eq_self.mpr ?_).symm⟩
  intro r used
  exact List.contains_iff_mem.mpr (List.mem_append_left _ used)

theorem step_adds {p : Query} {old : CNF Nat} {r : Clause Nat} (offered : r ∈ p.2)
    (generated : r ∈ narrow (p.1 ++ old)) : r ∈ step p old :=
  List.mem_filter.mpr ⟨offered,List.contains_iff_mem.mpr (List.mem_append_right _ generated)⟩

private theorem step_sound {p : Query} {old : CNF Nat} {a : Nat → Bool}
    (model : (p.1 ++ old).eval a = true) : CNF.eval a (step p old) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have seen := List.contains_iff_mem.mp (List.mem_filter.mp used).2
  rcases List.mem_append.mp seen with prior | derived
  · exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _ prior)
  · exact (CNF.eval_eq_true_iff ..).mp (narrow_sound model) _ derived

private theorem atRound_sublist (p : Query) (i : Nat) : (atRound p i).Sublist p.2 := by
  cases i with
  | zero => exact List.nil_sublist _
  | succ i =>
    change ((step p)^[i+1] []).Sublist _
    rw [Function.iterate_succ_apply']
    exact step_sublist ..

private theorem atRound_sound {p : Query} {a : Nat → Bool} (model : p.1.eval a = true) (i : Nat) :
    (atRound p i).eval a = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change CNF.eval a ((step p)^[i+1] []) = true
    rw [Function.iterate_succ_apply']
    apply step_sound
    change (p.1 ++ atRound p i).eval a = true
    rw [CNF.eval_append,model,ih]
    rfl

private theorem grows_until_fixed (p : Query) (i : Nat)
    (more : step p (atRound p i) ≠ atRound p i) : i ≤ (atRound p i).length := by
  induction i with
  | zero => omega
  | succ i ih =>
    have next : atRound p (i+1) = step p (atRound p i) := Function.iterate_succ_apply' ..
    have changes : step p (atRound p i) ≠ atRound p i := by
      intro eq
      exact more (by rw [next,eq,eq])
    have bigger := Nat.lt_of_not_ge fun same =>
      changes ((step_keeps p (atRound_sublist p i)).eq_of_length_le same).symm
    rw [next]
    exact Nat.lt_of_le_of_lt (ih changes) bigger

theorem close_fixed (p : Query) : step p (close p) = close p := by
  unfold close
  rw [settle_eq]
  change step p (atRound p p.2.length) = atRound p p.2.length
  by_contra changes
  have room := (step_sublist p (atRound p p.2.length)).length_le
  have full := grows_until_fixed p p.2.length changes
  exact changes ((step_keeps p (atRound_sublist p p.2.length)).eq_of_length_le (room.trans full)).symm

theorem close_sound {p : Query} {a : Nat → Bool} (model : p.1.eval a = true) : (close p).eval a = true := by
  unfold close
  rw [settle_eq]
  exact atRound_sound model p.2.length

theorem close_contains_round (p : Query) {i : Nat} (enough : i ≤ p.2.length) : atRound p i ⊆ close p := by
  have grows {j : Nat} (later : i ≤ j) : (atRound p i).Sublist (atRound p j) := by
    induction later with
    | refl => exact List.Sublist.refl _
    | @step j _ ih =>
      have next : atRound p (j+1) = step p (atRound p j) := Function.iterate_succ_apply' ..
      rw [next]
      exact ih.trans (step_keeps p (atRound_sublist p j))
  rw [close,settle_eq]
  exact (grows enough).subset

private theorem close_sublist (p : Query) : (close p).Sublist p.2 := by
  unfold close
  rw [settle_eq]
  exact atRound_sublist p p.2.length

private theorem current_name {f : CNF Nat} {r : Clause Nat} (used : r ∈ f ++ close (prepare f))
    (l : Literal Nat) (occurs : l ∈ r) : l ∈ signedNames f.distinctVars := by
  rcases List.mem_append.mp used with input | learned
  · exact signedNames_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,input,l.2,occurs⟩))
  · exact (mem_shortWords.mp ((close_sublist (prepare f)).subset learned)).2 occurs

theorem close_resolves (f : CNF Nat) {r : Clause Nat}
    (generated : r ∈ narrow (f ++ close (prepare f))) : r ∈ close (prepare f) := by
  obtain ⟨p,hp,q,hq,fromPair⟩ := narrow_mem.mp generated
  obtain ⟨width,l,_,_,rfl⟩ := pairRows_mem.mp fromPair
  have offered : resolved p q l ∈ (prepare f).2 := by
    apply mem_shortWords.mpr
    refine ⟨width,fun x used => ?_⟩
    rcases List.mem_append.mp (List.mem_dedup.mp used) with left | right
    · exact current_name hp x (List.mem_filter.mp left).1
    · exact current_name hq x (List.mem_filter.mp right).1
  rw [← close_fixed (prepare f)]
  exact step_adds offered generated

theorem close_inert {f : CNF Nat} (stuck : narrow f = []) : close (prepare f) = [] := by
  have no : step (prepare f) [] = [] := by simp [step,prepare,stuck]
  rw [close,settle_eq,Function.iterate_fixed no]

theorem strengthen_eval (f : CNF Nat) (a : Nat → Bool) : (strengthen f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [strengthen,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun yes => ⟨yes,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
  exact fun r hr => (CNF.eval_eq_true_iff ..).mp (close_sound (p := prepare f) yes) _ (List.mem_filter.mp hr).1

theorem strengthen_names (f : CNF Nat) : (strengthen f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with src | new
  · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,src,b,used⟩)
  · exact signedNames_mem.mp (current_name (List.mem_append_right _ (List.mem_filter.mp new).1) _ used)

theorem solve_exact {f : CNF Nat} {b : Bool} (answer : solve f = some b) : b = true ↔ f.Satisfiable :=
  (GuardMatchingTwoChains.solve_exact answer).trans (exists_congr fun a => by rw [strengthen_eval])

end CanonicalResidual.PinSummary.ExteriorScope.GuardResolutionChains
