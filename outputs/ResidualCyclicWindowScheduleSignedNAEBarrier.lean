import ResidualCyclicWindowScheduleSignedNAEStructure
import ResidualCNFFrontierIntermediateLower
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleSignedNAE

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Filter (atTop eventually_ge_atTop)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
  (decideWithPolyBudget decideWithPolyBudget_free_declines polyBudget polyBudget_poly)
open BalancedSplit.Schedule (wireExecute wireExecute_agrees)
open SchedulePadding (cleaned cleaned_exact cleaned_poly removeTautologies)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)

set_option maxHeartbeats 6500000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev C := encCNF
private abbrev O := encOption encBool
private abbrev V := encList N
private abbrev R := encClause N

private theorem row_poly (flip b : Bool) : ComputableInPolyTime (row flip b) U R := by
  let next := unary_add' (id' (encIn := U)) (const 1)
  let later := unary_add' (id' (encIn := U)) (const 2)
  let scope := cons' (id' (encIn := U)) (cons' next (cons' later (const [])))
  let residue := unary_mod' (id' (encIn := U)) (const 3)
  let changed := bool_and' (const flip) (decide_eq' residue (const 0))
  let bit := changed.ite (const (encOut := encBool) (!b)) (const b)
  exact (map (unary_to_binary.prod bit)).comp scope

private theorem pair_poly (flip : Bool) : ComputableInPolyTime (pair flip) U C :=
  cons' (row_poly flip true) (cons' (row_poly flip false) (const []))

private theorem sweep_poly (flip : Bool) : ComputableInPolyTime (sweep flip) U C :=
  flatMapWithInput (f := fun (_ : Nat) i => pair flip i)
    (range.comp (unary_sub' (id' (encIn := U)) (const 2)))
    ((pair_poly flip).comp (snd U U))

private theorem family_poly : ComputableInPolyTime family U C :=
  (listAppend' (sweep_poly false) (sweep_poly true)).comp (unary_mul' (const 3) (id' (encIn := U)))

private theorem polynomial_cap (d : Nat) : Cslib.PolynomiallyBounded (fun k => polyBudget d (family k)) := by
  have size := ((polyBudget_poly d).comp family_poly).polyBounded
  have unarySize : (fun n : Nat => (U n).length) = id := by
    funext n
    simp only [encUnary_apply,List.length_replicate,id_eq]
  rw [unarySize] at size
  exact size.polynomiallyBounded

theorem family_declines {d k : Nat} (enough : 2 ≤ k) (cap : polyBudget d (family k) < 2^k) :
    wireExecute d (input k) = none := by
  rw [wireExecute_agrees]
  have nonempty : sweep false (3*k) ≠ [] := by
    intro empty
    have used := row_mem (n := 3*k) (i := 0) (by omega) false true
    simp [empty] at used
  have live (i : Fin k) : 3*i.val ∈ GuardedCoreProjection.interface (sweep false (3*k)) (sweep true (3*k)) := by
    have below : 3*i.val < 3*k := by omega
    exact (GuardedCoreProjection.mem_interface ..).mpr
      ⟨(sweep_vars (n := 3*k) (by omega) false _).mpr below,(sweep_vars (n := 3*k) (by omega) true _).mpr below⟩
  have limited : decideWithPolyBudget d (family k) = none :=
    decideWithPolyBudget_free_declines nonempty (fun i => 3*i.val) live
      (fun bits => ⟨independent bits,sweep_model bits false,independent_read bits⟩) cap
  have act : BalancedSplit.step d (family k) = .inl none := by
    simp [BalancedSplit.step,limited,no_balanced_pivot enough]
  have distinct : wireDistinct (input k) = true := rfl
  simp [BalancedSplit.wireSolve,distinct,input_quotient,BalancedSplit.solve,family_phase enough,
    BalancedSplit.phaseAnswer,BalancedSplit.run,act,CanonicalResidual.ProjectionWidth.HullSplit.meet]

theorem cleaned_declines {d k : Nat} (enough : 2 ≤ k) (cap : polyBudget d (family k) < 2^k) :
    cleaned d (input k) = none := by
  have old := family_declines enough cap
  have distinct : wireDistinct (input k) = true := rfl
  have after : BalancedSplit.Schedule.execute d (family k) = none := by
    simpa only [BalancedSplit.Schedule.wireExecute,ite_eq_left distinct,input_quotient] using old
  simp [cleaned,distinct,input_quotient,(family_clean k).1,after,old]

theorem every_fixed_cleaned_budget_misses_sat (d : Nat) :
    ∀ᶠ k in atTop, input k ∈ cyclicWiredSAT ∧ cleaned d (input k) = none := by
  filter_upwards [(polynomial_cap d).eventually_lt_two_pow,eventually_ge_atTop 2] with k tight enough
  exact ⟨input_yes enough,cleaned_declines enough tight⟩

/-- Reuse the supplied order after applying the equality map and removing repeated names. -/
def projectedOrder (q : CopyQuery) : List Nat :=
  (q.2.1.map (wireRepresentative q.2.2)).dedup

private theorem projectedOrder_poly : ComputableInPolyTime projectedOrder encCopyQuery V := by
  let outer := id' (encIn := encCopyQuery)
  let old := outer.snd'.fst'
  let name := wireRepresentative_poly.comp ((fst encCopyQuery N).snd'.snd'.prod (snd encCopyQuery N))
  exact (AutarkyProfile.dedup_poly N).comp
    (mapWithInput (f := fun (q : CopyQuery) => wireRepresentative q.2.2) old name)

def windowFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (inspect (wireQuotient q) (projectedOrder q)).orElse (fun _ => cleaned d q)
  else none

theorem windowFirst_exact {d : Nat} {q : CopyQuery} {b : Bool}
    (got : windowFirst d q = some b) : b = true ↔ (wiredFormula q).Satisfiable := by
  unfold windowFirst at got
  split at got
  · rename_i distinct
    exact orElse_sound (fun _ h => (inspect_exact h).trans
      (wireQuotient_exact ((wireDistinct_exact q).mp distinct))) (fun _ => cleaned_exact) got
  · contradiction

theorem windowFirst_poly (d : Nat) : ComputableInPolyTime (windowFirst d) encCopyQuery O :=
  wireDistinct_poly.ite (orElse_poly (inspect_poly.comp (wireQuotient_poly.prod projectedOrder_poly))
    (cleaned_poly d)) (const none)

theorem windowFirst_accepts_family (d : Nat) {k : Nat} (enough : 2 ≤ k) :
    windowFirst d (input k) = some true := by
  have cert := input_certificate enough
  have ready : valid (family k) (List.range (3*k)) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1).2
  have distinct : wireDistinct (input k) = true := rfl
  have order : projectedOrder (input k) = List.range (3*k) := by
    change ((List.range (3*k)).map id).dedup = _
    rw [List.map_id,List.dedup_eq_self.mpr List.nodup_range]
  have accept := (exhaust_exact ready).2 ⟨independent (fun _ => false),family_model _⟩
  simp [windowFirst,distinct,input_quotient,order,inspect,ready,accept]

theorem windowFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : cleaned d q = some b) :
    windowFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases found : inspect (wireQuotient q) (projectedOrder q) with
    | none => simp [windowFirst,distinct,found,old]
    | some c =>
      have reply : windowFirst d q = some c := by simp [windowFirst,distinct,found]
      have same : c = b := Bool.eq_iff_iff.mpr ((windowFirst_exact reply).trans (cleaned_exact old).symm)
      exact same ▸ reply
  · simp [cleaned,distinct] at old

theorem compare_at_zero :
    cleaned 0 (input 16) = none ∧ windowFirst 0 (input 16) = some true :=
  ⟨cleaned_declines (by decide) (by decide +kernel),windowFirst_accepts_family 0 (by decide)⟩

#eval windowFirst 0 (input 3)

#print axioms family_declines
#print axioms every_fixed_cleaned_budget_misses_sat
#print axioms windowFirst_exact
#print axioms windowFirst_poly
#print axioms windowFirst_accepts_family
#print axioms windowFirst_retains
#print axioms compare_at_zero

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleSignedNAE
