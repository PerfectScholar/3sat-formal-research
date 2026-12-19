import ResidualImplicationPairRepairEntry
import ResidualPolarityChange
import ResidualUniqueAutarky
import CslibFrontier.Computability.Complexity.Problems.HornSAT

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 5200
set_option maxHeartbeats 1000000
attribute [local irreducible] HornSAT.solve HornSAT.assignment

def keepLit (denied : Word) (l : Literal Nat) : Bool := !l.2 || !denied.contains l.1

def strip (denied : Word) (r : Clause Nat) : Clause Nat := (r.filter (keepLit denied)).dedup

def isHornRow (r : Clause Nat) : Bool := decide ((r.filter Prod.snd).length ≤ 1)

def units (denied : Word) : CNF Nat := denied.map (fun v => [(v,false)])

def core (f : CNF Nat) (denied : Word) : CNF Nat :=
  units denied ++ (f.map (strip denied)).filter isHornRow

def impossible (h : CNF Nat) (v : Nat) : Bool := !HornSAT.solve ([(v,true)] :: h)

def step (f : CNF Nat) (denied : Word) : Word :=
  let h := core f denied
  f.vars.filter (fun v => denied.contains v || impossible h v)

def deniedAfter (f : CNF Nat) (n : Nat) : Word := (step f)^[n] []

def deniedFix (f : CNF Nat) : Word := deniedAfter f (f.numVars + 1)

def safe (f : CNF Nat) (d : Word) : Prop :=
  ∀ a : Nat → Bool, f.eval a = true → ∀ v ∈ d, a v = false

theorem units_exact (d : Word) (a : Nat → Bool) :
    (units d).eval a = true ↔ ∀ v ∈ d, a v = false := by
  simp [units,CNF.eval_eq_true_iff,Clause.eval_cons]

theorem isHornRow_exact (r : Clause Nat) : isHornRow r = true ↔ r.IsHorn := by
  simp [isHornRow,Clause.IsHorn]

theorem strip_exact {d : Word} {a : Nat → Bool} (known : ∀ v ∈ d, a v = false) (r : Clause Nat) :
    (strip d r).eval a = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,strip,List.mem_dedup,List.mem_filter]
  constructor
  · rintro ⟨l,⟨used,_⟩,bit⟩
    exact ⟨l,used,bit⟩
  · rintro ⟨l,used,bit⟩
    refine ⟨l,⟨used,?_⟩,bit⟩
    cases h : l.2 with
    | false => simp [keepLit,h]
    | true =>
      have absent : ¬ l.1 ∈ d := fun hd => Bool.false_ne_true ((known l.1 hd).symm.trans (bit.trans h))
      simp [keepLit,h,absent]

theorem core_horn (f : CNF Nat) (d : Word) : (core f d).IsHorn := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp left
    exact Nat.zero_le _
  · exact (isHornRow_exact r).mp (List.mem_filter.mp right).2

theorem core_of_model {f : CNF Nat} {d : Word} (invariant : safe f d)
    {a : Nat → Bool} (model : f.eval a = true) : (core f d).eval a = true := by
  have zeros := invariant a model
  rw [core,CNF.eval_append]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(units_exact ..).mpr zeros,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  exact (strip_exact zeros q).trans ((CNF.eval_eq_true_iff ..).mp model q hq)

private theorem positiveUnit_horn {h : CNF Nat} (rules : h.IsHorn) (v : Nat) :
    CNF.IsHorn ([(v,true)] :: h) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | tail
  · exact le_rfl
  · exact rules r tail

theorem impossible_exact {h : CNF Nat} (rules : h.IsHorn) (v : Nat) :
    impossible h v = true ↔ ∀ a : Nat → Bool, h.eval a = true → a v = false := by
  have behavior : HornSAT.solve ([(v,true)] :: h) = true ↔ ∃ a : Nat → Bool, h.eval a = true ∧ a v = true := by
    rw [HornSAT.solve_eq_true_iff,and_iff_right (positiveUnit_horn rules v)]
    simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_cons,and_comm]
  rw [impossible,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ HornSAT.solve ([(v,true)] :: h) = true) ↔ _
  rw [not_congr behavior]
  constructor
  · intro denied a model
    exact Bool.eq_false_of_not_eq_true (fun yes => denied ⟨a,model,yes⟩)
  · rintro blocked ⟨a,model,yes⟩
    exact Bool.false_ne_true ((blocked a model).symm.trans yes)

theorem step_safe {f : CNF Nat} {d : Word} (invariant : safe f d) : safe f (step f d) := by
  intro a model v hv
  obtain ⟨_,denial⟩ := List.mem_filter.mp hv
  rcases Bool.or_eq_true_iff.mp denial with old | new
  · exact invariant a model v (List.contains_iff_mem.mp old)
  · exact (impossible_exact (core_horn f d) v).mp new a (core_of_model invariant model)

theorem deniedAfter_safe (f : CNF Nat) (n : Nat) : safe f (deniedAfter f n) := by
  induction n with
  | zero => intro a model v seen; exact (List.not_mem_nil seen).elim
  | succ n ih =>
    rw [deniedAfter,Function.iterate_succ_apply']
    exact step_safe ih

theorem deniedAfter_sublist (f : CNF Nat) (n : Nat) : (deniedAfter f n).Sublist f.vars := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    rw [deniedAfter,Function.iterate_succ_apply']
    exact List.filter_sublist

theorem deniedAfter_increases (f : CNF Nat) (n : Nat) : deniedAfter f n ⊆ deniedAfter f (n+1) := by
  intro v hv
  rw [deniedAfter,Function.iterate_succ_apply']
  exact List.mem_filter.mpr ⟨(deniedAfter_sublist f n).subset hv,Bool.or_eq_true_iff.mpr
    (.inl (List.contains_iff_mem.mpr hv))⟩

theorem deniedFix_fixed (f : CNF Nat) : step f (deniedFix f) = deniedFix f := by
  classical
  let s (n : Nat) := (deniedAfter f n).toFinset
  have included (n : Nat) : s n ⊆ s (n+1) := fun v hv => List.mem_toFinset.mpr
    (deniedAfter_increases f n (List.mem_toFinset.mp hv))
  have mono : Monotone (fun n => (s n).card) := monotone_nat_of_le_succ fun n => Finset.card_le_card (included n)
  have bounded (n : Nat) : (s n).card ≤ f.numVars := by
    have sub : s n ⊆ f.vars.toFinset := fun v hv => List.mem_toFinset.mpr
      ((deniedAfter_sublist f n).subset (List.mem_toFinset.mp hv))
    exact Finset.card_le_card sub
  have canon (n : Nat) : deniedAfter f n = f.vars.filter (fun v => (deniedAfter f n).contains v) := by
    cases n with
    | zero => simp [deniedAfter]
    | succ n =>
      simp only [deniedAfter,Function.iterate_succ_apply',step]
      apply List.filter_congr
      intro v present
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,List.mem_filter,present,true_and]
  have next (n : Nat) (eq : (s n).card = (s (n+1)).card) : deniedAfter f (n+1) = deniedAfter f (n+2) := by
    have sets := Finset.eq_of_subset_of_card_le (included n) eq.ge
    have mem (v : Nat) : v ∈ deniedAfter f n ↔ v ∈ deniedAfter f (n+1) := by
      simpa only [s,List.mem_toFinset] using (Finset.ext_iff.mp sets v)
    have eqState : deniedAfter f n = deniedAfter f (n+1) := calc
      _ = f.vars.filter (fun v => (deniedAfter f n).contains v) := canon n
      _ = f.vars.filter (fun v => (deniedAfter f (n+1)).contains v) := by
        apply List.filter_congr
        intro v _
        exact Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using mem v)
      _ = _ := (canon (n+1)).symm
    have equalSteps := congrArg (step f) eqState
    simpa only [deniedAfter,Function.iterate_succ_apply'] using equalSteps
  have stab (n : Nat) (eq : (s n).card = (s (n+1)).card) : (s (n+1)).card = (s (n+2)).card := by
    simp only [s,next n eq]
  have equality := Nat.stabilises_of_monotone mono bounded stab (n := f.numVars + 1) (by omega)
  simpa only [deniedFix,deniedAfter,Function.iterate_succ_apply'] using (next f.numVars equality.symm).symm

def frame (f : CNF Nat) : CNF Nat := core f (deniedFix f)

def completion (f : CNF Nat) : Nat → Bool := HornSAT.assignment (frame f)

def run (f : CNF Nat) : Option Bool :=
  let h := frame f
  if !HornSAT.solve h then some false
  else if f.eval (HornSAT.assignment h) then some true else none

theorem completion_le {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) (v : Nat) :
    completion f v ≤ a v :=
  HornSAT.assignment_le_of_eval (core_horn f (deniedFix f))
    (core_of_model (deniedAfter_safe f (f.numVars + 1)) model) v

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable := by
  have invariant : safe f (deniedFix f) := deniedAfter_safe f (f.numVars + 1)
  change (if !HornSAT.solve (frame f) then some false
    else if f.eval (completion f) then some true else none) = some b at answer
  cases live : HornSAT.solve (frame f) with
  | false =>
    have bo : false = b := by simpa [live] using answer
    have empty : ¬ f.Satisfiable := by
      rintro ⟨a,model⟩
      have yes := (HornSAT.solve_eq_true_iff _).mpr ⟨core_horn f (deniedFix f),a,core_of_model invariant model⟩
      exact Bool.false_ne_true (live.symm.trans yes)
    simp [← bo,empty]
  | true =>
    cases fit : f.eval (completion f) with
    | false => simp [live,fit] at answer
    | true =>
      have bo : true = b := by simpa [live,fit] using answer
      simp [← bo,show f.Satisfiable from ⟨completion f,fit⟩]

theorem completion_greatest_flips {f : CNF Nat} {a : Nat → Bool}
    (model : f.eval a = true) (v : Nat) (changed : a v = false) : completion f v = false := by
  have below := completion_le model v
  rw [changed] at below
  cases h : completion f v with
  | false => rfl
  | true => exact ((by decide : ¬ (true ≤ false)) (h ▸ below)).elim

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn
