import ResidualBorrowedCoverObstructions

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.SemanticSupport

set_option maxRecDepth 19000
set_option maxHeartbeats 2400000

def erasesToClass (table : Rows) (pool : List Pick) (v : Nat) : Bool :=
  ChoiceMatching.verified table (ChoiceMatching.tags table (erase pool v))

def liftBranch (r : Rows) (v : Nat) (b : Bool) (model : List Nat) : List Nat :=
  (pivots r).filter fun x => if x = v then b else model.contains x

def leaf (g : Rows) : Option (List Nat) :=
  (Choice.recover g (pivots g)).orElse fun _ => recoverResources g (pivots g)

def branch (r : Rows) (v : Nat) (b : Bool) : Option (List Nat) :=
  (leaf (r.restrict v b)).map (liftBranch r v b)

def tryName (r table : Rows) (pool : List Pick) (v : Nat) : Option (List Nat) :=
  if erasesToClass table pool v then (branch r v false).orElse fun _ => branch r v true else none

def candidateNames (table : Rows) (pool : List Pick) : List Nat :=
  (witness table pool).elim [] varsOf

theorem candidate_count (table : Rows) (ps : List Pick) :
    (candidateNames table ps).length ≤ 4 := by
  cases hit : witness table ps with
  | none => simp [candidateNames,hit]
  | some path =>
    have count : (varsOf path).length ≤ path.length := by
      unfold varsOf
      simpa only [List.length_map] using (List.dedup_sublist (path.map fun d => d.2.1)).length_le
    simpa [candidateNames,hit] using count.trans (witness_size hit)

def tryResidual (r : Rows) : Option (List Nat) :=
  let table := collisions r
  let ps := pool r
  if r.all legalRow then (candidateNames table ps).findSome? (tryName r table ps) else none

def restore (trail : Clause') (ns vs : List Nat) : List Nat :=
  ns.filter (Oriented.readTrail trail vs.contains)

def recoverObstruction (q : Rows) (ns : List Nat) : Option (List Nat) :=
  let run := unitRun q
  (tryResidual (tidy run.2)).map (restore run.1 ns)

private theorem pivots_cover {r : Rows} : r.vars ⊆ pivots r := by
  intro x hx
  simpa [pivots] using hx

private theorem leaf_sound {g : Rows} {vs : List Nat} (hit : leaf g = some vs) :
    g.eval vs.contains = true := by
  cases first : Choice.recover g (pivots g) with
  | none =>
    exact recover_resources_sound pivots_cover (by simpa [leaf,first] using hit)
  | some ws =>
    have same : ws = vs := by simpa [leaf,first] using hit
    subst vs
    exact Choice.recover_sound pivots_cover first

theorem branch_sound {r : Rows} {v : Nat} {b : Bool} {vs : List Nat}
    (hit : branch r v b = some vs) : r.eval vs.contains = true := by
  cases solve : leaf (r.restrict v b) with
  | none => simp [branch,solve] at hit
  | some ws =>
    have same : liftBranch r v b ws = vs := by simpa [branch,solve] using hit
    subst vs
    have model := leaf_sound solve
    rw [CNF.eval_restrict] at model
    refine (CNF.eval_congr ?_).trans model
    intro x hx
    have key := pivots_cover hx
    by_cases atPivot : x = v
    · subst x
      cases b <;> simp [liftBranch,key]
    · simp [liftBranch,key,atPivot]

theorem try_residual_sound {r : Rows} {vs : List Nat} (hit : tryResidual r = some vs) :
    r.eval vs.contains = true := by
  unfold tryResidual at hit
  dsimp only at hit
  split at hit
  next =>
    obtain ⟨_,v,_,_,ok,_⟩ := List.findSome?_eq_some_iff.mp hit
    unfold tryName at ok
    split at ok
    next =>
      cases first : branch r v false with
      | none => exact branch_sound (by simpa [first] using ok)
      | some ws =>
        have same : ws = vs := by simpa [first] using ok
        subst vs
        exact branch_sound first
    next => contradiction
  next => contradiction

theorem recover_sound {q : Rows} {ns vs : List Nat} (scope : q.vars ⊆ ns)
    (hit : recoverObstruction q ns = some vs) : q.eval vs.contains = true := by
  cases solve : tryResidual (tidy (unitRun q).2) with
  | none => simp [recoverObstruction,solve] at hit
  | some ws =>
    have same : restore (unitRun q).1 ns ws = vs := by simpa [recoverObstruction,solve] using hit
    subst vs
    have model := try_residual_sound solve
    rw [tidy_eval,unit_run_exact] at model
    refine (CNF.eval_congr ?_).trans (Oriented.read_trail_exact (a := ws.contains) model)
    intro x hx
    simp [restore,scope hx]

def LeafReady (g : Rows) : Prop :=
  (∀ row ∈ g.unitPropagate, row.length ≤ 2) ∨
    (binaryReady (tidy g.unitPropagate) = false ∧ ready (tidy g.unitPropagate) = true)

private theorem leaf_complete {g : Rows} (canRead : LeafReady g) (sat : g.Satisfiable) :
    (leaf g).isSome = true := by
  rcases canRead with thin | ⟨wide,good⟩
  · have binary := (Choice.recover_binary_complete (pivots g) thin).mpr sat
    cases first : Choice.recover g (pivots g) <;> simp_all [leaf]
  · have resources := (recover_resources_complete (pivots g) wide good).mpr sat
    cases first : Choice.recover g (pivots g) <;> simp_all [leaf]

private theorem branch_complete {r : Rows} {v : Nat} {b : Bool}
    (canRead : LeafReady (r.restrict v b)) (sat : (r.restrict v b).Satisfiable) :
    (branch r v b).isSome = true := by
  have got := leaf_complete canRead sat
  cases hit : leaf (r.restrict v b) <;> simp_all [branch]

theorem try_residual_complete {r : Rows} {path : List Pick} {v : Nat} {color : Pick → Pick}
    (legal : r.all legalRow = true)
    (hit : witness (collisions r) (pool r) = some path)
    (repairs : ChoiceMatching.Scheme (collisions r) (erase (pool r) v) color)
    (both : ∀ b : Bool, LeafReady (r.restrict v b)) :
    (tryResidual r).isSome = true ↔ r.Satisfiable := by
  constructor
  · intro accepted
    cases look : tryResidual r with
    | none => simp [look] at accepted
    | some model => exact ⟨model.contains,try_residual_sound look⟩
  · rintro ⟨a,model⟩
    have present := every_one_variable_repair_hits hit color repairs
    have member : v ∈ candidateNames (collisions r) (pool r) := by simpa [candidateNames,hit] using present
    have good : erasesToClass (collisions r) (pool r) v = true := ChoiceMatching.discovers_scheme repairs
    have restricted : (r.restrict v (a v)).Satisfiable := by
      refine ⟨a,?_⟩
      simpa [CNF.eval_restrict,Function.update_eq_self] using model
    have accepted := branch_complete (both (a v)) restricted
    cases result : tryResidual r with
    | some _ => rfl
    | none =>
      have miss : (candidateNames (collisions r) (pool r)).findSome?
          (tryName r (collisions r) (pool r)) = none := by simpa [tryResidual,legal] using result
      have failed := List.findSome?_eq_none_iff.mp miss v member
      rw [tryName,ite_eq_left good] at failed
      cases phase : a v <;> cases first : branch r v false <;> simp_all

def offerFrom (f : Rows) (es : Catalog) (seed : Nat) : Option Rows :=
  let q := query f es seed
  (recoverObstruction q (pivots q)).bind fun vs => attemptCached f (chosen es vs.contains)

def offer (p : Context) (seed : Nat) : Option Rows := offerFrom p.1 (selected p seed) seed

def scan (p : Context) : Option Rows := (p.2.1.map Prod.fst).findSome? (offer p)

def nextObstruction (f : Rows) : Option Rows := scan (prepare f)

theorem offer_uses_block {f g : Rows} {seed : Nat}
    (hit : offer (prepare f) seed = some g) : ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  let es := selected (prepare f) seed
  let q := query f es seed
  change (recoverObstruction q (pivots q)).bind (fun vs => attemptCached f (chosen es vs.contains)) = some g at hit
  cases data : recoverObstruction q (pivots q) with
  | none => simp [data] at hit
  | some vs =>
    have selected_sound : es ⊆ catalog f := by
      intro e h
      unfold es selected prepare at h
      exact (List.mem_filter.mp h).1
    have sound : chosen es vs.contains ⊆ catalog f := fun _ h => selected_sound (List.mem_filter.mp h).1
    have tried : attemptCached f (chosen es vs.contains) = some g := by simpa [data] using hit
    rw [cached_attempt_exact sound] at tried
    split at tried
    next enough => exact ⟨_,by simpa only [List.length_map] using enough,tried⟩
    next => contradiction

theorem next_obstruction_details {f g : Rows} (hit : nextObstruction f = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  obtain ⟨_,seed,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact offer_uses_block found

theorem next_obstruction_exact {f g : Rows} (hit : nextObstruction f = some g) :
    g ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  obtain ⟨_,_,used⟩ := next_obstruction_details hit
  exact attempt_block_ThreeSAT used

#print axioms next_obstruction_details
#print axioms next_obstruction_exact

#print axioms candidate_count
#print axioms branch_sound
#print axioms try_residual_sound
#print axioms recover_sound
#print axioms try_residual_complete

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions
