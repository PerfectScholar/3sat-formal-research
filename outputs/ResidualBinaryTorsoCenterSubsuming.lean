import ResidualBinaryTorsoCenterSaturationNative
import ResidualWidthThreeNative

/-! Alternate self-subsuming resolution with certified opposite-name substitution. -/
namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming

open Cslib.Logic.PL Cslib.Complexity
open WidthThreeProjection (subsumes subsumes_exact)

abbrev Lit := Literal Nat
abbrev Row := Clause Nat

def remove (l : Lit) (r : Row) : Row := r.filter (· != l)

def witness (l : Lit) (tail s : Row) : Bool :=
  s.contains l.negate && subsumes (remove l.negate s,tail)

def available (f : CNF Nat) (r : Row) (l : Lit) : Bool :=
  f.any (witness l (remove l r))

def chosen (f : CNF Nat) (r : Row) : Option Lit := r.find? (available f r)

def trim (f : CNF Nat) (r : Row) : Row := (chosen f r).elim r (fun l => remove l r)

def shorten (f : CNF Nat) : CNF Nat := (f.map (trim f)).dedup

theorem witness_iff {l : Lit} {tail s : Row} :
    witness l tail s = true ↔ l.negate ∈ s ∧ remove l.negate s ⊆ tail := by
  simp only [witness,Bool.and_eq_true,List.contains_iff_mem,subsumes_exact]

theorem available_iff {f : CNF Nat} {r : Row} {l : Lit} : available f r l = true ↔
    ∃ s ∈ f,l.negate ∈ s ∧ remove l.negate s ⊆ remove l r := by
  simp only [available,List.any_eq_true,witness_iff]

theorem trim_sublist (f : CNF Nat) (r : Row) : (trim f r).Sublist r := by
  cases h : chosen f r with
  | none => simp [trim,h]
  | some l => simp [trim,h,remove]

theorem trim_shorter {f : CNF Nat} {r : Row} {l : Lit} (h : chosen f r = some l) :
    (trim f r).length < r.length := by
  rw [trim,h,Option.elim_some,remove]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨l,List.mem_of_find?_eq_some h,by simp⟩

private theorem opposite_false {l : Lit} {a : Nat → Bool} (h : a l.1 = l.2) :
    a l.negate.1 ≠ l.negate.2 := by
  rcases l with ⟨v,b⟩
  cases b <;> simp_all [Std.Sat.Literal.negate]

theorem removal_sound {f : CNF Nat} {r : Row} {l : Lit} (evidence : available f r l = true)
    {a : Nat → Bool} (source : r.eval a = true) (model : f.eval a = true) :
    (remove l r).eval a = true := by
  obtain ⟨lit,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp source
  by_cases same : lit = l
  · subst lit
    obtain ⟨s,hs,_,inside⟩ := available_iff.mp evidence
    obtain ⟨other,ho,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model s hs)
    have away : other ≠ l.negate := fun h => opposite_false yes (by simpa only [h] using good)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨other,inside (List.mem_filter.mpr ⟨ho,bne_iff_ne.mpr away⟩),good⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨lit,List.mem_filter.mpr ⟨used,bne_iff_ne.mpr same⟩,yes⟩

theorem shorten_eval (f : CNF Nat) (a : Nat → Bool) : (shorten f).eval a = f.eval a := by
  rw [shorten,WidthThreeProjection.dedup_eval,Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro model r hr
    have solved := model _ (List.mem_map_of_mem hr)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp solved
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(trim_sublist f r).subset hl,yes⟩
  · intro model r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have yes := model s hs
    cases h : chosen f s with
    | none => simpa [trim,h] using yes
    | some l =>
      have ready := List.find?_some h
      simpa [trim,h] using removal_sound ready yes ((CNF.eval_eq_true_iff ..).mpr model)

theorem shorten_width {f : CNF Nat} {k : Nat} (bound : ∀ r ∈ f,r.length ≤ k) :
    ∀ s ∈ shorten f,s.length ≤ k := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  exact (trim_sublist f r).length_le.trans (bound r hr)

theorem shorten_vars (f : CNF Nat) : (shorten f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨s,hs,b,hit⟩ := CNF.mem_vars.mp used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  exact CNF.mem_vars.mpr ⟨r,hr,b,(trim_sublist f r).subset hit⟩

private theorem map_pointwise_length (f : CNF Nat) (rs : CNF Nat) :
    (rs.map (trim f)).flatten.length ≤ rs.flatten.length ∧
      ((rs.map (trim f)).flatten.length = rs.flatten.length → rs.map (trim f) = rs) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have small := (trim_sublist f r).length_le
    simp only [List.map_cons,List.flatten_cons,List.length_append]
    refine ⟨Nat.add_le_add small ih.1,fun equal => ?_⟩
    have sameRow : trim f r = r := (trim_sublist f r).eq_of_length (by omega)
    rw [sameRow,ih.2 (by omega)]

private theorem vars_cons_length (r : Row) (rs : CNF Nat) : (CNF.vars (r::rs)).length = r.length + rs.vars.length := by
  simp [CNF.vars]

private theorem merge_mass (q : Query) : (Saturation.merge q).vars.length ≤ q.1.vars.length := by
  let emit := output q.2 q.2.1
  have saved (r : Row) : (CNF.vars (emit r)).length ≤ r.length := by
    cases h : emit r with
    | nil => simp [CNF.vars]
    | cons c cs =>
      have one := one_output q.2 q.2.1 r
      change (emit r).length ≤ 1 at one
      rw [h,List.length_cons] at one
      have empty : cs = [] := List.length_eq_zero_iff.mp (by omega)
      subst cs
      have inside : c ∈ output q.2 q.2.1 r := by change c ∈ emit r; rw [h]; exact List.mem_cons_self
      simpa [h,CNF.vars] using output_width q.2 q.2.1 inside
  have go (rs : CNF Nat) : (CNF.vars (rs.flatMap emit)).length ≤ rs.vars.length := by
    induction rs with
    | nil => exact le_rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,CNF.vars_append,List.length_append,vars_cons_length]
      exact Nat.add_le_add (saved r) ih
  exact go q.1

def fuel (f : CNF Nat) : Nat := f.vars.length + f.length + f.distinctVars.length

private theorem names_le {f g : CNF Nat} (subset : g.vars ⊆ f.vars) : g.numVars ≤ f.numVars :=
  Finset.card_le_card (fun _ h => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp h)))

theorem shorten_decreases {f : CNF Nat} (changed : shorten f ≠ f) : fuel (shorten f) < fuel f := by
  have rowSub := List.dedup_sublist (f.map (trim f))
  have rows : (shorten f).length ≤ f.length := rowSub.length_le.trans (List.length_map ..).le
  have mass : (shorten f).vars.length ≤ (CNF.vars (f.map (trim f))).length := by
    simp only [CNF.vars,List.length_map]
    exact rowSub.flatten.length_le
  have mapped : (CNF.vars (f.map (trim f))).length ≤ f.vars.length := by
    simpa only [CNF.vars,List.length_map] using (map_pointwise_length f f).1
  have names := names_le (shorten_vars f)
  simp only [fuel,CNF.length_distinctVars]
  by_contra! h
  have common : (shorten f).length = (f.map (trim f)).length := by simp only [List.length_map]; omega
  have same : (CNF.vars (f.map (trim f))).length = f.vars.length := by omega
  have changeBack := (map_pointwise_length f f).2 (by simpa only [CNF.vars,List.length_map] using same)
  exact changed ((rowSub.eq_of_length common).trans changeBack)

theorem saturation_decreases {f : CNF Nat} {p : Pins} (h : Saturation.pick f = some p) :
    fuel (Saturation.step f) < fuel f := by
  have names := Saturation.step_decreases h
  have rows : (Saturation.step f).length ≤ f.length := by
    simpa [Saturation.step,h] using Saturation.merge_rows (f,p)
  have mass : (Saturation.step f).vars.length ≤ f.vars.length := by
    simpa [Saturation.step,h] using merge_mass (f,p)
  simp only [fuel,CNF.length_distinctVars]
  omega

def step (f : CNF Nat) : CNF Nat :=
  let body := shorten f
  if body == f then Saturation.step f else body

theorem step_decreases {f : CNF Nat} (changed : step f ≠ f) : fuel (step f) < fuel f := by
  by_cases h : shorten f = f
  · cases p : Saturation.pick f with
    | none => exact (changed (by simp [step,h,Saturation.step,p])).elim
    | some pair => simpa [step,h] using saturation_decreases p
  · simpa [step,h] using shorten_decreases h

theorem step_fixed_iff (f : CNF Nat) : step f = f ↔ shorten f = f ∧ Saturation.pick f = none := by
  constructor
  · intro fixed
    have unchanged : shorten f = f := by
      by_contra h
      simp [step,h] at fixed
    refine ⟨unchanged,?_⟩
    cases choice : Saturation.pick f with
    | none => rfl
    | some p =>
      have unchangedByAlias : Saturation.step f = f := by simpa [step,unchanged] using fixed
      have drop := Saturation.step_decreases choice
      rw [unchangedByAlias] at drop
      exact (Nat.lt_irrefl _ drop).elim
  · rintro ⟨same,none⟩
    simp [step,same,Saturation.step,none]

theorem step_width {f : CNF Nat} {k : Nat} (bound : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ step f,r.length ≤ k := by
  by_cases h : shorten f = f
  · simpa [step,h] using Saturation.step_width bound
  · simpa [step,h] using shorten_width bound

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases h : shorten f = f
  · suffices (Saturation.step f).Satisfiable ↔ f.Satisfiable by simpa [step,h] using this
    exact ⟨fun ⟨a,yes⟩ => let ⟨b,_,good⟩ := (Saturation.step_exact f a).mp yes; ⟨b,good⟩,
      fun ⟨a,good⟩ => ⟨a,(Saturation.step_exact f a).mpr ⟨a,fun _ _ => rfl,good⟩⟩⟩
  · simp only [step,beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false,CNF.Satisfiable,shorten_eval]

abbrev State := Bool × CNF Nat

def tick (s : State) : State :=
  if s.1 then s else
    let next := step s.2
    (next == s.2,next)

def run (f : CNF Nat) : CNF Nat := (tick^[fuel f] (false,f)).2

theorem tick_projection (s : State) (cached : s.1 = true → step s.2 = s.2) :
    (tick s).2 = step s.2 ∧ ((tick s).1 = true → step (tick s).2 = (tick s).2) := by
  rcases s with ⟨done,f⟩
  cases done
  · constructor
    · rfl
    · intro same
      have fixed : step f = f := by simpa [tick] using same
      simp [tick,fixed]
  · have h := cached rfl
    simp [tick,h]

theorem iterate_projection (f : CNF Nat) (n : Nat) :
    (tick^[n] (false,f)).2 = step^[n] f ∧
      ((tick^[n] (false,f)).1 = true → step (tick^[n] (false,f)).2 = (tick^[n] (false,f)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have next := tick_projection _ ih.2
    exact ⟨next.1.trans (congrArg step ih.1),next.2⟩

theorem run_projection (f : CNF Nat) : run f = (step^[fuel f]) f := (iterate_projection f (fuel f)).1

theorem run_fixed (f : CNF Nat) : step (run f) = run f := by
  have bound (n : Nat) (g : CNF Nat) (size : fuel g ≤ n) : step ((step^[n]) g) = (step^[n]) g := by
    induction n generalizing g with
    | zero =>
      by_contra h
      have drop := step_decreases (show step g ≠ g from h)
      omega
    | succ n ih =>
      by_cases h : step g = g
      · simpa only [Function.iterate_fixed h] using h
      · have drop := step_decreases h
        rw [Function.iterate_succ_apply]
        exact ih (step g) (by omega)
  rw [run_projection]
  exact bound (fuel f) f le_rfl

theorem run_exhausts_both (f : CNF Nat) : shorten (run f) = run f ∧ Saturation.pick (run f) = none :=
  (step_fixed_iff (run f)).mp (run_fixed f)

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  have all (n : Nat) : ((step^[n]) f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih
  rw [run_projection]
  exact all (fuel f)

def solve (f : CNF Nat) : Option Bool :=
  (Articulation.Contraction.Sweep.solve (run f)).orElse (fun _ => Saturation.solve f)

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable :=
  Mixed.orElse_sound (fun _ out => (Articulation.Contraction.Sweep.solve_exact out).trans (run_sat f))
    (fun _ => Saturation.solve_exact) h

theorem solve_retains {f : CNF Nat} {b : Bool} (h : Saturation.solve f = some b) : solve f = some b := by
  cases news : Articulation.Contraction.Sweep.solve (run f) with
  | none => simpa [solve,news] using h
  | some a =>
    have same := Bool.eq_iff_iff.mpr (((Articulation.Contraction.Sweep.solve_exact news).trans (run_sat f)).trans
      (Saturation.solve_exact h).symm)
    simp [solve,news,same]

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming
