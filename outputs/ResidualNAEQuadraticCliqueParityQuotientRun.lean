import ResidualNAEQuadraticCliqueParityQuotientModel
import ResidualNAEQuadraticCliqueCubicClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient

open Cslib.Logic.PL
open Iteration (Feasible)
open Recover

set_option maxHeartbeats 4500000

def withinWeight (es : List Coupling) (ns : List Nat) : Int :=
  if ns.length ≤ 1 then 0 else TwoClasses.within es ns

def classes (es : List Coupling) (ns : List Nat) : List (List Nat) :=
  (ns.map fun u => ns.filter (TwoClasses.twins es ns u)).eraseDups

def discover (es : List Coupling) : Blocks :=
  (classes es (liveNames es)).map fun ns => (ns,withinWeight es ns)

def cross (es : List Coupling) (b c : Block) : Int :=
  TwoClasses.lookupWeight es (rep b) (rep c)

def render (names : Block → List Nat) (es : List Coupling) (bs : Blocks) : List Coupling :=
  (bs.flatMap fun b => uniform (names b) b.2) ++
    (pairs bs).flatMap fun bc => TwoClasses.crossing (names bc.1) (names bc.2) (cross es bc.1 bc.2)

def compact (es : List Coupling) : List Coupling := es.filter fun r => r.2 != 0

def fits (es template : List Coupling) : Bool :=
  (es.length == template.length) && es.all template.contains

def distinctNames (bs : Blocks) : Bool :=
  let ns := bs.flatMap Prod.fst
  ns.length == ns.eraseDups.length

def dominant (es : List Coupling) (bs : Blocks) : Bool :=
  bs.all fun b => decide (incident (cross es) b bs ≤ b.2)

def reduce (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  let bs := discover c.2
  let template := compact (render Prod.fst c.2 bs)
  if distinctNames bs && dominant c.2 bs && fits c.2 template then
    some (c.1 + credit bs, compact (render (oddNames ∘ Prod.fst) c.2 bs))
  else none

private theorem append_cost (a : Nat → Bool) (es fs : List Coupling) :
    energyCost a (es ++ fs) = energyCost a es + energyCost a fs := by
  simp [energyCost]

theorem render_cost (names : Block → List Nat) (es : List Coupling) (bs : Blocks) (a : Nat → Bool) :
    energyCost a (render names es bs) = energyCost a (blockRows names (cross es) bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [render,blockRows,List.flatMap_cons,pairs_cons,List.flatMap_append,
      List.flatMap_map,append_cost] at ih ⊢
    linear_combination ih

theorem compact_cost (es : List Coupling) (a : Nat → Bool) :
    energyCost a (compact es) = energyCost a es := by
  induction es with
  | nil => rfl
  | cons r es ih =>
    by_cases z : r.2 = 0
    · simpa [compact,energyCost,couplingCost,z] using ih
    · simp only [compact,List.filter_cons,ne_eq,z,not_false_eq_true,bne_iff_ne] at *
      simpa [energyCost] using congrArg (fun x => couplingCost a r + x) ih

theorem fits_perm {es template : List Coupling} (canon : Fixed.Canonical es)
    (hit : fits es template = true) : es.Perm template := by
  obtain ⟨size,entries⟩ := Bool.and_eq_true_iff.mp hit
  have unique : es.Nodup := List.Nodup.of_map Prod.fst canon.1
  have covers : es ⊆ template := fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp entries r hr)
  exact (unique.subperm covers).perm_of_length_le (beq_iff_eq.mp size).symm.le

theorem reduce_exact {e r : Energy} (hit : reduce e = some r) : Feasible r ↔ Feasible e := by
  let c := Budget.normalize e
  let bs := discover c.2
  let template := compact (render Prod.fst c.2 bs)
  let residual := (c.1 + credit bs,compact (render (oddNames ∘ Prod.fst) c.2 bs))
  change (if distinctNames bs && dominant c.2 bs && fits c.2 template then some residual else none) =
    some r at hit
  split at hit
  · rename_i check
    rw [← Option.some.inj hit]
    obtain ⟨pre,fit⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨distinct,diag⟩ := Bool.and_eq_true_iff.mp pre
    have perm := fits_perm (Fixed.normalize_canonical e) fit
    let ns := bs.flatMap Prod.fst
    have len : ns.length = ns.eraseDups.length := beq_iff_eq.mp distinct
    have nd : ns.Nodup := by
      have eq : ns.eraseDups = ns := (List.eraseDups_sublist _).eq_of_length len.symm
      rw [← eq]
      exact List.nodup_eraseDups _
    have dom := diagonal_of_bounds (cross c.2) Prod.snd bs (fun _ _ => TwoClasses.lookup_comm ..)
      (fun b seen => of_decide_eq_true (List.all_eq_true.mp diag b seen))
    have model := quotient_exact bs (cross c.2) c.1 nd dom
    apply Iff.trans _ (Budget.normalize_feasible e)
    refine Iff.trans ?_ (Iff.trans model.symm ?_)
    · apply exists_congr
      intro a
      change energyCost a (compact (render (oddNames ∘ Prod.fst) c.2 bs)) ≤ _ ↔
        energyCost a (blockRows (oddNames ∘ Prod.fst) (cross c.2) bs) ≤ _
      rw [compact_cost,render_cost]
    · apply exists_congr
      intro a
      have same := (perm.map (couplingCost a)).sum_eq
      change energyCost a c.2 = energyCost a template at same
      change energyCost a (blockRows Prod.fst (cross c.2) bs) ≤ _ ↔ energyCost a c.2 ≤ _
      rw [same]
      dsimp [template]
      rw [compact_cost,render_cost]
  · contradiction

def decideReduced (clauses : Nat) (e : Energy) : Option Bool :=
  if e.2.isEmpty then some (decide (0 ≤ e.1)) else Residual.terminal (clauses,e)

theorem decide_reduced_exact {clauses : Nat} {e : Energy} {b : Bool}
    (hit : decideReduced clauses e = some b) : b = true ↔ Feasible e := by
  unfold decideReduced at hit
  split at hit
  · rename_i empty
    have out := (Option.some.inj hit).symm
    rw [out,decide_eq_true_eq]
    unfold Feasible
    rw [List.isEmpty_iff.mp empty]
    simp only [energyCost,List.map_nil,List.sum_nil,exists_const]
    exact_mod_cast (Iff.rfl : 0 ≤ e.1 ↔ 0 ≤ e.1)
  · exact Residual.terminal_exact hit

def attempt (clauses : Nat) (e : Energy) : Option Bool := (reduce e).bind (decideReduced clauses)

theorem attempt_exact {clauses : Nat} {e : Energy} {b : Bool} (hit : attempt clauses e = some b) :
    b = true ↔ Feasible e := by
  obtain ⟨r,cert,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (decide_reduced_exact answer).trans (reduce_exact cert)

def cubicPrefix (e : Energy) : Energy :=
  (Recover.FourBoundary.Closure.intermediateWith Cubic.next e (liveNames e.2).length).1

theorem cubic_prefix_exact (e : Energy) : Feasible (cubicPrefix e) ↔ Feasible e :=
  (Recover.FourBoundary.Closure.intermediate_with_properties (fun hit => (Cubic.next_properties hit).1)
    e (liveNames e.2).length).feasible

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (attempt clauses e).orElse fun _ =>
    (attempt clauses (cubicPrefix e)).orElse fun _ => Cubic.Closure.run clauses e

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem run_exact {clauses : Nat} {e : Energy} {b : Bool} (hit : run clauses e = some b) :
    b = true ↔ Feasible e := by
  cases h : attempt clauses e with
  | some out => exact attempt_exact (show attempt clauses e = some b by simpa [run,h] using hit)
  | none =>
    cases p : attempt clauses (cubicPrefix e) with
    | some out =>
      exact (attempt_exact (show attempt clauses (cubicPrefix e) = some b by simpa [run,h,p] using hit)).trans
        (cubic_prefix_exact e)
    | none => exact Cubic.Closure.run_exact (show Cubic.Closure.run clauses e = some b by simpa [run,h,p] using hit)

theorem run_refines {clauses : Nat} {e : Energy} {b : Bool} (hit : Cubic.Closure.run clauses e = some b) :
    run clauses e = some b := by
  cases current : run clauses e with
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr ((run_exact current).trans (Cubic.Closure.run_exact hit).symm)
    rw [same]
  | none =>
    have h : attempt clauses e = none := by
      cases result : attempt clauses e <;> simp [run,result] at current ⊢
    have p : attempt clauses (cubicPrefix e) = none := by
      cases result : attempt clauses (cubicPrefix e) <;> simp [run,h,result] at current ⊢
    simp [run,h,p,hit] at current

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨e,h,result⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_exact result).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a h).2.mp ha⟩,
    fun ⟨a,ha⟩ => ⟨a,(compile_exact a h).2.mpr ha⟩⟩

#print axioms reduce_exact
#print axioms decide_reduced_exact
#print axioms attempt_exact
#print axioms cubic_prefix_exact
#print axioms run_exact
#print axioms run_refines
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient
