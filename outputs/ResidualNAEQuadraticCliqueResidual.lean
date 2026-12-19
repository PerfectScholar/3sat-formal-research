import ResidualNAEQuadraticCliqueTwoClasses
import ResidualNAEQuadraticFixedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual

open Cslib Cslib.Logic.PL Cslib.Complexity
open Iteration (Feasible)
open Recover Recover.FiveBoundary
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
  (paired paired_eval)

set_option maxHeartbeats 5900000

abbrev Query := Nat × Energy

def withinBudget (q : Query) : Prop := Budget.mass q.2 ≤ 8*q.1

def closed (q : Query) : Prop := withinBudget q ∧ Budget.normalize q.2 = q.2 ∧ Closure.next q.1 q.2 = none

def initial (q : Query) : Option Bool :=
  (TwoClasses.fast q.2).orElse (fun _ => TripleBoundary.run q.1 q.2)

def terminal (q : Query) : Option Bool :=
  (TwoClasses.fast q.2).orElse (fun _ => PairBoundary.run q.1 q.2)

def unresolved (q : Query) : Prop := closed q ∧ terminal q = none

def reduce (q : Query) : Query := (q.1,Closure.close q.1 q.2)

def prepare (q : Query) : Option Bool × Query :=
  match initial q with
  | some b => (some b,q)
  | none =>
    let r := reduce q
    (terminal r,r)

def run (q : Query) : Option Bool := (prepare q).1

def finish (fallback : Query → Bool) (q : Query) : Bool :=
  let r := prepare q
  match r.1 with
  | some b => b
  | none => fallback r.2

theorem reduce_exact (q : Query) : Feasible (reduce q).2 ↔ Feasible q.2 :=
  (Closure.close_properties q.1 q.2).feasible

theorem reduce_fixed (q : Query) : Closure.next (reduce q).1 (reduce q).2 = none :=
  Recover.FourBoundary.Closure.close_with_fixed (fun hit => (Closure.next_properties hit).1) q.2

theorem next_canonical {n : Nat} {e r : Energy} (hit : Closure.next n e = some r) : Fixed.Canonical r.2 := by
  cases pair : PairBoundary.Summary.next n e with
  | some p =>
    have step : PairBoundary.Summary.next n e = some r := by
      simpa [Closure.next,Recover.FourBoundary.Closure.next,BoundaryClosure.next,pair] using hit
    obtain ⟨_,_,rewrite⟩ := PairBoundary.Summary.next_witness step
    rw [(PairBoundary.Summary.rewrite_read rewrite).1]
    exact Fixed.normalize_canonical _
  | none =>
    cases three : TripleBoundary.next n e with
    | some p =>
      have step : TripleBoundary.next n e = some r := by
        simpa [Closure.next,Recover.FourBoundary.Closure.next,BoundaryClosure.next,pair,three] using hit
      obtain ⟨_,_,rewrite⟩ := TripleBoundary.next_witness step
      rw [(TripleBoundary.rewrite_read rewrite).1]
      exact Fixed.normalize_canonical _
    | none =>
      cases four : Recover.FourBoundary.Select.next n e with
      | some p =>
        have step : Recover.FourBoundary.Select.next n e = some r := by
          simpa [Closure.next,Recover.FourBoundary.Closure.next,BoundaryClosure.next,pair,three,four] using hit
        obtain ⟨_,cut,_,_,rewrite,_⟩ := List.findSome?_eq_some_iff.mp step
        let parent := Budget.normalize (Recover.FourBoundary.Select.selectedRaw (64*n) n e cut)
        change (if parent.2.length < e.2.length then some parent else none) = some r at rewrite
        split at rewrite
        · rw [← Option.some.inj rewrite]
          exact Fixed.normalize_canonical _
        · contradiction
      | none =>
        have step : Recover.FiveBoundary.Select.next n e = some r := by
          simpa [Closure.next,Recover.FourBoundary.Closure.next,BoundaryClosure.next,pair,three,four] using hit
        obtain ⟨_,_,_,_,rewrite,_⟩ := List.findSome?_eq_some_iff.mp step
        rw [(Recover.FiveBoundary.Select.rewrite_read rewrite).1]
        exact Fixed.normalize_canonical _

theorem reduce_normalized (q : Query) : Budget.normalize (reduce q).2 = (reduce q).2 := by
  let search := Closure.next q.1
  have invariant (i : Nat) : Fixed.Canonical (Recover.FourBoundary.Closure.intermediateWith search q.2 i).1.2 := by
    induction i with
    | zero => exact Fixed.normalize_canonical q.2
    | succ i ih =>
      let s := Recover.FourBoundary.Closure.intermediateWith search q.2 i
      rw [Recover.FourBoundary.Closure.intermediateWith,Function.iterate_succ_apply']
      change Fixed.Canonical (Recover.FourBoundary.Closure.advanceWith search s).1.2
      cases active : s.2 with
      | false => simpa [Recover.FourBoundary.Closure.advanceWith,active] using ih
      | true =>
        cases choice : search s.1 with
        | none => simpa [Recover.FourBoundary.Closure.advanceWith,active,choice] using ih
        | some r => simpa [Recover.FourBoundary.Closure.advanceWith,active,choice] using next_canonical choice
  exact Fixed.normalize_id (invariant q.2.2.length)

theorem reduce_eq_of_closed {q : Query} (h : closed q) : reduce q = q := by
  let search := Closure.next q.1
  let advance := Recover.FourBoundary.Closure.advanceWith search
  have start : Recover.FourBoundary.Closure.start q.2 = (q.2,true) := by
    simp [Recover.FourBoundary.Closure.start,h.2.1]
  have idle : advance (q.2,false) = (q.2,false) := rfl
  have stop : advance (q.2,true) = (q.2,false) := by
    simp [advance,Recover.FourBoundary.Closure.advanceWith,search,h.2.2]
  have stays (i : Nat) : ((advance^[i]) (q.2,true)).1 = q.2 := by
    cases i with
    | zero => rfl
    | succ j => rw [Function.iterate_succ_apply,stop,Function.iterate_fixed idle]
  refine Prod.ext rfl ?_
  change ((advance^[q.2.2.length]) (Recover.FourBoundary.Closure.start q.2)).1 = q.2
  rw [start]
  exact stays _

theorem reduce_closed {q : Query} (mass : Budget.mass q.2 ≤ 4*q.1) : closed (reduce q) := by
  have limit := (Closure.close_properties q.1 q.2).mass_le
  refine ⟨?_,reduce_normalized q,reduce_fixed q⟩
  change Budget.mass (Closure.close q.1 q.2) ≤ 8*q.1
  omega

theorem initial_exact {q : Query} {b : Bool} (hit : initial q = some b) : b = true ↔ Feasible q.2 := by
  cases answer : TwoClasses.fast q.2 with
  | none => exact TripleBoundary.run_exact (show TripleBoundary.run q.1 q.2 = some b by
      simpa [initial,answer] using hit)
  | some a => exact TwoClasses.fast_exact (show TwoClasses.fast q.2 = some b by simpa [initial,answer] using hit)

theorem terminal_exact {q : Query} {b : Bool} (hit : terminal q = some b) : b = true ↔ Feasible q.2 := by
  cases answer : TwoClasses.fast q.2 with
  | none =>
    have old : PairBoundary.run q.1 q.2 = some b := by simpa [terminal,answer] using hit
    have summary : PairBoundary.Summary.run q.1 q.2 = some b := by simp [PairBoundary.Summary.run,old]
    exact PairBoundary.Summary.run_exact summary
  | some a => exact TwoClasses.fast_exact (show TwoClasses.fast q.2 = some b by simpa [terminal,answer] using hit)

theorem prepare_exact (q : Query) : Feasible (prepare q).2.2 ↔ Feasible q.2 := by
  cases h : initial q with
  | none => simpa [prepare,h] using reduce_exact q
  | some b => simp [prepare,h]

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ Feasible q.2 := by
  cases h : initial q with
  | some a => exact initial_exact (show initial q = some b by simpa [run,prepare,h] using hit)
  | none =>
    have done : terminal (reduce q) = some b := by simpa [run,prepare,h] using hit
    exact (terminal_exact done).trans (reduce_exact q)

theorem prepare_unresolved {q : Query} (mass : Budget.mass q.2 ≤ 4*q.1) (hit : run q = none) :
    unresolved (prepare q).2 := by
  cases h : initial q with
  | some a => simp [run,prepare,h] at hit
  | none =>
    have pending : terminal (reduce q) = none := by simpa [run,prepare,h] using hit
    simpa only [prepare,h] using (show unresolved (reduce q) from ⟨reduce_closed mass,pending⟩)

theorem unresolved_shapes {q : Query} (promised : unresolved q) :
    Recover.BoundaryClosure.next q.1 q.2 = none ∧
      Recover.FourBoundary.Select.next q.1 q.2 = none ∧ Recover.FiveBoundary.Select.next q.1 q.2 = none ∧
      TwoClasses.fast q.2 = none ∧ PairBoundary.run q.1 q.2 = none := by
  have joint := promised.1.2.2
  have endChecks := promised.2
  cases low : Recover.BoundaryClosure.next q.1 q.2 with
  | some r => simp [Closure.next,Recover.FourBoundary.Closure.next,low] at joint
  | none =>
    cases four : Recover.FourBoundary.Select.next q.1 q.2 with
    | some r => simp [Closure.next,Recover.FourBoundary.Closure.next,low,four] at joint
    | none =>
      have five : Recover.FiveBoundary.Select.next q.1 q.2 = none := by
        simpa [Closure.next,Recover.FourBoundary.Closure.next,low,four] using joint
      cases two : TwoClasses.fast q.2 with
      | some b => simp [terminal,two] at endChecks
      | none => exact ⟨rfl,rfl,five,rfl,by simpa [terminal,two] using endChecks⟩

theorem run_refines {q : Query} {b : Bool} (hit : TwoClasses.run q.1 q.2 = some b) : run q = some b := by
  cases h : initial q with
  | some a =>
    have done : run q = some a := by simp [run,prepare,h]
    have same : a = b := Bool.eq_iff_iff.mpr ((run_exact done).trans (TwoClasses.run_exact hit).symm)
    exact same ▸ done
  | none =>
    have shape : TwoClasses.fast q.2 = none ∧ TripleBoundary.run q.1 q.2 = none := by
      cases first : TwoClasses.fast q.2 with
      | some a => simp [initial,first] at h
      | none => exact ⟨rfl,by simpa [initial,first] using h⟩
    have final : PairBoundary.run (reduce q).1 (reduce q).2 = some b := by
      simpa [TwoClasses.run,Closure.run,shape.1,shape.2,reduce] using hit
    cases after : TwoClasses.fast (reduce q).2 with
    | none => simpa [run,prepare,h,terminal,after] using final
    | some a =>
      have done : run q = some a := by simp [run,prepare,h,terminal,after]
      have same : a = b := Bool.eq_iff_iff.mpr ((run_exact done).trans (TwoClasses.run_exact hit).symm)
      exact same ▸ done

theorem finish_exact (fallback : Query → Bool)
    (correct : ∀ q, unresolved q → (fallback q = true ↔ Feasible q.2))
    {q : Query} (mass : Budget.mass q.2 ≤ 4*q.1) : finish fallback q = true ↔ Feasible q.2 := by
  cases hit : run q with
  | some b =>
    have eq : finish fallback q = b := by simp [finish,show (prepare q).1 = some b from hit]
    exact eq ▸ run_exact hit
  | none =>
    have eq : finish fallback q = fallback (prepare q).2 := by simp [finish,show (prepare q).1 = none from hit]
    rw [eq]
    exact (correct _ (prepare_unresolved mass hit)).trans (prepare_exact q)

private def reject : Query := (1,(-1,[]))

def source (f : CNF Nat) : Query :=
  if EUThreeSAT.syntaxCheck f then
    let p := paired f
    ((compile p).map (fun e => (p.length,e))).getD reject
  else reject

theorem source_exact (f : CNF Nat) : Feasible (source f).2 ↔ f ∈ NAEEUThreeSAT := by
  by_cases valid : EUThreeSAT.syntaxCheck f = true
  · have width := (EUThreeSAT.syntaxCheck_iff f).mp valid
    obtain ⟨e,compiled⟩ := Fixed.paired_compile f width
    simp only [source,valid,ite_true,compiled,Option.map_some,Option.getD_some,
      NAEEUThreeSAT,Set.mem_ofPred_eq,width,true_and]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,by rw [← paired_eval]; exact (compile_exact a compiled).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a compiled).2.mpr (by rwa [paired_eval])⟩⟩
  · have no : ¬ f.IsExactThreeDistinct := fun width => valid ((EUThreeSAT.syntaxCheck_iff f).mpr width)
    have impossible : ¬ Feasible reject.2 := by
      rintro ⟨a,h⟩
      norm_num [reject,energyCost] at h
    simp [source,valid,NAEEUThreeSAT,no,impossible]

theorem source_budget (f : CNF Nat) : Budget.mass (source f).2 ≤ 4*(source f).1 := by
  by_cases valid : EUThreeSAT.syntaxCheck f = true
  · obtain ⟨e,compiled⟩ := Fixed.paired_compile f ((EUThreeSAT.syntaxCheck_iff f).mp valid)
    simpa only [source,valid,ite_true,compiled,Option.getD_some,Option.map_some] using
      Recover.FourBoundary.Select.compiled_mass compiled
  · simp [source,valid,reject,Budget.mass,Budget.edgeMass]

def ClosedFeasible : Set Query := {q | closed q ∧ Feasible q.2}
def UnresolvedFeasible : Set Query := {q | unresolved q ∧ Feasible q.2}

#print axioms reduce_closed
#print axioms reduce_normalized
#print axioms reduce_eq_of_closed
#print axioms prepare_exact
#print axioms run_exact
#print axioms prepare_unresolved
#print axioms unresolved_shapes
#print axioms run_refines
#print axioms finish_exact
#print axioms source_exact
#print axioms source_budget

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual
