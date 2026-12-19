import ResidualCyclicWindowSchedulePaddingConnectivity
import ResidualCNFFrontierIntermediateLower
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import ResidualHornPairNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.SchedulePadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Filter (atTop eventually_ge_atTop)
open BalancedSplit.Schedule (wireExecute wireExecute_agrees execute execute_agrees execute_poly)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
  (decideWithPolyBudget decideWithPolyBudget_prefix_declines polyBudget polyBudget_poly)
open SignedPropagationSubstitution (tautology tautology_true)

set_option maxHeartbeats 5500000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev O := encOption encBool

private theorem row_poly : ComputableInPolyTime (fun p : Nat × Nat => row p.1 p.2)
    (encPair N N) (encClause N) := by
  let x := fst N N
  let y := snd N N
  let pos := const (encIn := encPair N N) (encOut := encBool) true
  let neg := const (encIn := encPair N N) (encOut := encBool) false
  exact cons' (x.prod pos) (cons' (x.prod neg) (cons' (y.prod pos) (const [])))

private theorem nextNames_poly : ComputableInPolyTime (fun p : Nat × Nat => nextNames p.1 p.2)
    (encPair U U) (encList U) := by
  let x := snd U U
  let choices := cons' (unary_add' x (const 1)) (cons' (unary_add' x (const 2)) (const []))
  let q := encPair U U
  have test := unary_lt' (snd q U) (fst q U).fst'
  exact filterWithInput (test := fun (p : Nat × Nat) y => decide (y<p.1)) choices test

private theorem sweep_poly : ComputableInPolyTime sweep U C := by
  let ctx := encPair U U
  let look := fst ctx U
  let rowCode := row_poly.comp ((unary_to_binary.comp look.snd').prod (unary_to_binary.comp (snd ctx U)))
  let app := mapWithInput (f := fun (p : Nat × Nat) y => row p.2 y) nextNames_poly rowCode
  exact flatMapWithInput (f := fun n x => (nextNames n x).map (row x)) range app

theorem twice_poly : ComputableInPolyTime twice U C := listAppend' sweep_poly sweep_poly

private theorem polynomial_cap (d : Nat) : Cslib.PolynomiallyBounded (fun n => polyBudget d (twice n)) := by
  have size := ((polyBudget_poly d).comp twice_poly).polyBounded
  have encSize : (fun n : Nat => (U n).length) = id := by
    funext n
    simp only [encUnary_apply,List.length_replicate,id_eq]
  rw [encSize] at size
  exact size.polynomiallyBounded

theorem family_declines {d n : Nat} (enough : 4 ≤ n) (cap : polyBudget d (twice n) < 2^n) :
    wireExecute d (input n) = none := by
  rw [wireExecute_agrees]
  have nonempty : sweep n ≠ [] := by
    intro empty
    have used := (sweep_vars (n := n) (by omega) 0).mpr (by omega)
    simp [empty,CNF.vars] at used
  have states : decideWithPolyBudget d (twice n) = none :=
    decideWithPolyBudget_prefix_declines (left := sweep n) (right := sweep n) nonempty (sweep_true n)
      (fun i => (GuardedCoreProjection.mem_interface _ _ i.val).mpr
        ⟨(sweep_vars (n := n) (by omega) _).mpr i.isLt,(sweep_vars (n := n) (by omega) _).mpr i.isLt⟩) cap
  have act : BalancedSplit.step d (twice n) = .inl none := by
    simp [BalancedSplit.step,states,no_balanced_pivot enough]
  have distinct : wireDistinct (input n) = true := rfl
  simp [BalancedSplit.wireSolve,distinct,input_quotient,BalancedSplit.solve,twice_phase enough,
    BalancedSplit.phaseAnswer,BalancedSplit.run,act,CanonicalResidual.ProjectionWidth.HullSplit.meet]

theorem every_fixed_budget_misses_sat (d : Nat) :
    ∀ᶠ n in atTop, input n ∈ cyclicWiredSAT ∧ wireExecute d (input n) = none := by
  filter_upwards [(polynomial_cap d).eventually_lt_two_pow, eventually_ge_atTop 4] with n tight enough
  exact ⟨input_yes enough,family_declines enough tight⟩

def removeTautologies (f : CNF Nat) : CNF Nat := f.filter (fun r => !tautology r)

private theorem eval_removeTautologies (f : CNF Nat) (a : Nat → Bool) :
    (removeTautologies f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes r used
    by_cases h : tautology r = true
    · exact tautology_true r a h
    · exact yes r (List.mem_filter.mpr ⟨used,by simp [h]⟩)
  · exact fun yes r used => yes r (List.mem_filter.mp used).1

private theorem removeTautologies_poly : ComputableInPolyTime removeTautologies C C :=
  filter (bool_not.comp HornPair.tautology_poly)

/-- Remove tautologies before constructing the frontier. Keep the earlier entry as a fallback. -/
def cleaned (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (execute d (removeTautologies (wireQuotient q))).orElse (fun _ => wireExecute d q)
  else none

theorem cleaned_exact {d : Nat} {q : CopyQuery} {b : Bool} (known : cleaned d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold cleaned at known
  split at known
  · rename_i distinct
    apply BinaryTorsoPath.Mixed.orElse_sound _ (fun _ => BalancedSplit.Schedule.wireExecute_exact) known
    intro r out
    have raw : (removeTautologies (wireQuotient q)).Satisfiable ↔ (wireQuotient q).Satisfiable :=
      exists_congr (fun a => by rw [eval_removeTautologies])
    rw [execute_agrees] at out
    exact (BalancedSplit.solve_exact out).trans (raw.trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
  · contradiction

theorem cleaned_poly (d : Nat) : ComputableInPolyTime (cleaned d) encCopyQuery O :=
  wireDistinct_poly.ite (BinaryTorsoPath.Mixed.orElse_poly
    ((execute_poly d).comp (removeTautologies_poly.comp wireQuotient_poly))
    (BalancedSplit.Schedule.wireExecute_poly d)) (const none)

theorem cleaned_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : wireExecute d q = some b) :
    cleaned d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases found : execute d (removeTautologies (wireQuotient q)) with
    | none => simp [cleaned,distinct,found,old]
    | some c =>
      have reply : cleaned d q = some c := by simp [cleaned,distinct,found]
      have same : c = b := Bool.eq_iff_iff.mpr
        ((cleaned_exact reply).trans (BalancedSplit.Schedule.wireExecute_exact old).symm)
      exact same ▸ reply
  · simp [BalancedSplit.Schedule.wireExecute,distinct] at old

theorem cleaned_accepts_family (d n : Nat) : cleaned d (input n) = some true := by
  have vanishes : removeTautologies (twice n) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c used
    obtain ⟨inside,keep⟩ := List.mem_filter.mp used
    obtain ⟨x,y,_,_,_,rfl⟩ := twice_row inside
    have taut : tautology (row x y) = true := by
      apply List.any_eq_true.mpr
      refine ⟨(x,true),by simp [row],List.contains_iff_mem.mpr ?_⟩
      simp [row,PropagationRepair.opposite]
    simp [taut] at keep
  have distinct : wireDistinct (input n) = true := rfl
  simp only [cleaned,distinct,ite_true,input_quotient,vanishes,execute_agrees]
  rfl

theorem compare_at_zero :
    wireExecute 0 (input 16) = none ∧ cleaned 0 (input 16) = some true :=
  ⟨family_declines (by decide) (by decide +kernel),cleaned_accepts_family 0 16⟩

#eval (wireExecute 0 (input 16),cleaned 0 (input 16))

#print axioms twice_poly
#print axioms family_declines
#print axioms every_fixed_budget_misses_sat
#print axioms cleaned_exact
#print axioms cleaned_poly
#print axioms cleaned_retains
#print axioms cleaned_accepts_family
#print axioms compare_at_zero

end CanonicalResidual.SettledCutBarriers.CyclicWindow.SchedulePadding
