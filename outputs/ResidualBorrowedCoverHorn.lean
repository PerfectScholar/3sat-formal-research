import ResidualBorrowedCoverChoiceSolver
import ResidualHornOrientation

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open scoped List

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def orientation (f : Rows) : Nat → Bool := TwoSAT.assignment (Orientation.checks f)

def liftedModel (g : Rows) (mask : Nat → Bool) : Nat → Bool :=
  PolarityChange.assignment mask (HornSAT.assignment g)

def readTrail (trail : Clause') (a : Nat → Bool) (v : Nat) : Bool :=
  if trail.contains (v,true) then true else if trail.contains (v,false) then false else a v

def fromOriented (p : Clause' × Rows) (ns : List Nat) : Option (List Nat) :=
  if binaryReady p.2 then none else
    let checks := Orientation.checks p.2
    if TwoSAT.solve checks then
      let mask := TwoSAT.assignment checks
      let g := PolarityChange.formula mask p.2
      if HornSAT.solve g then some (ns.filter (readTrail p.1 (liftedModel g mask))) else none
    else none

def recoverOriented (q : Rows) (ns : List Nat) : Option (List Nat) :=
  fromOriented (unitRun q) ns

theorem read_trail_exact {q : Rows} {a : Nat → Bool} (model : q.unitPropagate.eval a = true) :
    q.eval (readTrail (unitRun q).1 a) = true := by
  rw [unit_run_exact]
  apply (CNF.eval_unitPropagate_iff ..).mp
  constructor
  · intro l seen
    rcases l with ⟨v,b⟩
    cases b with
    | false =>
      have apart : (v,true) ∉ q.unitTrail := by
        intro both
        have eq := List.inj_on_of_nodup_map q.unitTrail_nodup_vars seen both (by rfl)
        simp at eq
      simp [readTrail,apart,seen]
    | true => simp [readTrail,seen]
  · have same : q.unitPropagate.eval (readTrail q.unitTrail.reverse a) = q.unitPropagate.eval a := by
      apply CNF.eval_congr
      intro v hv
      have absent (b : Bool) : (v,b) ∉ q.unitTrail := by
        intro h
        have keep := q.vars_unitPropagate_subset (List.mem_toFinset.mpr hv)
        exact (Finset.mem_sdiff.mp keep).2 (List.mem_toFinset.mpr (List.mem_map_of_mem h))
      simp [readTrail,absent]
    exact same.trans model

theorem oriented_model_sound {r : Rows} {mask : Nat → Bool}
    (yes : HornSAT.solve (PolarityChange.formula mask r) = true) :
    r.eval (liftedModel (PolarityChange.formula mask r) mask) = true := by
  obtain ⟨horn,sat⟩ := (HornSAT.solve_eq_true_iff _).mp yes
  exact (PolarityChange.formula_eval ..).symm.trans
    (HornSAT.eval_assignment_of_satisfiable horn sat)

theorem oriented_agreement_subset {r : Rows} (valid : TwoSAT.solve (Orientation.checks r) = true)
    (sat : r.Satisfiable) {a : Nat → Bool} (model : r.eval a = true) :
    ∀ v, PolarityChange.assignment (orientation r)
        (liftedModel (Orientation.oriented r) (orientation r)) v = true →
      PolarityChange.assignment (orientation r) a v = true := by
  have horn := Orientation.oriented_horn valid
  have image : (Orientation.oriented r).Satisfiable :=
    (PolarityChange.formula_sat (orientation r) r).mpr sat
  have other : (Orientation.oriented r).eval (PolarityChange.assignment (orientation r) a) = true := by
    change (PolarityChange.formula (orientation r) r).eval
      (PolarityChange.assignment (orientation r) a) = true
    rwa [PolarityChange.formula_eval,PolarityChange.assignment_inverse]
  intro v hit
  have chosen : HornSAT.assignment (Orientation.oriented r) v = true := by
    simpa only [liftedModel,PolarityChange.assignment_inverse] using hit
  have order := (HornSAT.isLeast_assignment horn image).2 other v
  exact (Bool.le_iff_imp.mp order) chosen

theorem recover_oriented_sound {q : Rows} {ns vs : List Nat} (scope : q.vars ⊆ ns)
    (hit : recoverOriented q ns = some vs) : q.eval vs.contains = true := by
  simp only [recoverOriented,fromOriented] at hit
  split at hit
  next => contradiction
  next =>
    split at hit
    next =>
      split at hit
      next yes =>
        have sound := oriented_model_sound yes
        have sat := read_trail_exact (q := q) (by simpa only [unit_run_exact] using sound)
        rw [← Option.some.inj hit]
        have same : q.eval (ns.filter (readTrail (unitRun q).1
            (liftedModel (PolarityChange.formula (orientation (unitRun q).2) (unitRun q).2)
              (orientation (unitRun q).2)))).contains =
            q.eval (readTrail (unitRun q).1
              (liftedModel (PolarityChange.formula (orientation (unitRun q).2) (unitRun q).2)
                (orientation (unitRun q).2))) := by
          apply CNF.eval_congr
          intro v hv
          simp [scope hv]
        exact same.trans (by simpa only [unit_run_exact,orientation] using sat)
      next => contradiction
    next => contradiction

theorem recover_oriented_complete {q : Rows} (ns : List Nat)
    (wide : binaryReady q.unitPropagate = false) (renames : Orientation.Renamable q.unitPropagate) :
    (recoverOriented q ns).isSome = true ↔ q.Satisfiable := by
  have checks := (Orientation.solve_checks _).mpr renames
  have equivalence : HornSAT.solve (Orientation.oriented q.unitPropagate) = true ↔ q.Satisfiable := by
    rw [HornSAT.solve_eq_true_iff,and_iff_right (Orientation.oriented_horn checks)]
    exact (PolarityChange.formula_sat ..).trans (CNF.satisfiable_unitPropagate_iff _)
  simpa [recoverOriented,fromOriented,unit_run_exact,wide,checks,Orientation.oriented] using equivalence

def offerFrom (f : Rows) (es : Catalog) (seed : Nat) : Option Rows :=
  let q := query f es seed
  (recoverOriented q (pivots q)).bind fun vs => attemptCached f (chosen es vs.contains)

def offerHorn (p : Context) (seed : Nat) : Option Rows := offerFrom p.1 (selected p seed) seed

def scanHorn (p : Context) : Option Rows := (p.2.1.map Prod.fst).findSome? (offerHorn p)

def nextHorn (f : Rows) : Option Rows := scanHorn (prepare f)

theorem recovered_query_model {f : Rows} {es : Catalog} {seed : Nat} {vs : List Nat}
    (hit : recoverOriented (query f es seed) (pivots (query f es seed)) = some vs) :
    (query f es seed).eval vs.contains = true :=
  recover_oriented_sound (fun _ h => by simpa [pivots] using h) hit

theorem horn_offer_uses_block {f g : Rows} {seed : Nat} (hit : offerHorn (prepare f) seed = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  let es := selected (prepare f) seed
  let q := query f es seed
  change (recoverOriented q (pivots q)).bind (fun vs => attemptCached f (chosen es vs.contains)) = some g at hit
  cases data : recoverOriented q (pivots q) with
  | none => simp [data] at hit
  | some vs =>
    have selected_sound : es ⊆ catalog f := by
      intro e h
      unfold es selected prepare at h
      exact (List.mem_filter.mp h).1
    have sound : chosen es vs.contains ⊆ catalog f :=
      fun _ h => selected_sound (List.mem_filter.mp h).1
    have tried : attemptCached f (chosen es vs.contains) = some g := by simpa [data] using hit
    rw [cached_attempt_exact sound] at tried
    split at tried
    next enough => exact ⟨_,by simpa only [List.length_map] using enough,tried⟩
    next => contradiction

theorem next_horn_hit {f g : Rows} (hit : nextHorn f = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  obtain ⟨_,seed,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact horn_offer_uses_block found

theorem next_horn_none_exact (f : Rows) :
    nextHorn f = none ↔ ∀ seed ∈ f.vars, offerHorn (prepare f) seed = none := by
  simp [nextHorn,scanHorn,prepare,catalog,pivots,List.findSome?_eq_none_iff]

#print axioms read_trail_exact
#print axioms oriented_model_sound
#print axioms oriented_agreement_subset
#print axioms recover_oriented_sound
#print axioms recover_oriented_complete
#print axioms recovered_query_model
#print axioms horn_offer_uses_block
#print axioms next_horn_hit
#print axioms next_horn_none_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented
