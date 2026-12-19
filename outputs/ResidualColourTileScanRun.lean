import ResidualColourTileScanComplete
import ResidualColourOnePortPeelNative
import ResidualColourSequentialPeelNative

namespace CanonicalResidual.ColourApexFold.TileScan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection (Proposal exterior)

set_option maxHeartbeats 1100000

attribute [local irreducible] TileMatcher.identify TileMatcher.simplify in
theorem scan_progress {g t : Graph} (someTile : scan g = some t) :
    t.1.Sublist g.1 ∧ t.2.Sublist (PairQuotient.pool t.1) ∧ t.1.length < g.1.length := by
  change (orderedCuts g).findSome? (fun e => fromCut (g,e)) = some t at someTile
  obtain ⟨e,_,accepted⟩ := List.exists_of_findSome?_eq_some someTile
  let frame := TwoPortProjection.Discovery.frame (g,e)
  let subproblem : TwoPortProjection.Discovery.Cut × Graph := ((g,e),frame)
  change (frame.1.findSome? fun s => atSeed (subproblem,s)) = some t at accepted
  obtain ⟨s,_,offered⟩ := List.exists_of_findSome?_eq_some accepted
  let p : Proposal := (g,e,TwoPortProjection.Discovery.component (frame,s))
  change atProposal p = some t at offered
  unfold atProposal at offered
  split at offered
  · rename_i size
    cases seen : TileMatcher.identify p with
    | none => simp [seen] at offered
    | some hole =>
      have built : TileMatcher.simplify p hole = t := Option.some.inj
        (by simpa only [seen,Option.map_some] using offered)
      have closed := (TileMatcher.identify_sound seen).2.1
      have dropped : p.2.2 ≠ [] := fun empty => by simp [eligibleSize,empty] at size
      obtain ⟨x,hx⟩ : ∃ x,x ∈ p.2.2 := List.exists_mem_of_ne_nil _ dropped
      have strict : (exterior p.1 p.2.2).1.length < g.1.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,closed.contained hx,by simpa using hx⟩
      rw [← built]
      unfold TileMatcher.simplify
      split <;> exact ⟨List.filter_sublist,PairQuotient.normalize_edges _,strict⟩
  · contradiction

def step (g : Graph) : Graph := (scan g).getD g

theorem step_exact (g : Graph) : Colourable (step g) 3 ↔ Colourable g 3 := by
  cases hit : scan g with
  | none => simp [step,hit]
  | some t => simpa [step,hit] using scan_exact hit

theorem step_same_iff (g : Graph) : step g = g ↔ scan g = none := by
  cases hit : scan g with
  | none => simp [step,hit]
  | some t =>
    simpa [step,hit] using (show t ≠ g from fun eq => (Nat.ne_of_lt (scan_progress hit).2.2) (congrArg (List.length ∘ Prod.fst) eq))

private theorem step_within {base current : Graph} (inside : PairQuotient.Within base (some current)) :
    PairQuotient.Within base (some (step current)) := by
  intro t made
  obtain rfl := Option.some.inj made
  obtain ⟨nodes,edges⟩ := inside current rfl
  cases hit : scan current with
  | none => simpa only [step,hit,Option.getD_none] using And.intro nodes edges
  | some t =>
    obtain ⟨sub,pool,_⟩ := scan_progress hit
    rw [step,hit,Option.getD_some]
    exact ⟨sub.trans nodes,pool.trans (PairQuotient.pool_sublist (sub.trans nodes))⟩

private theorem stable_after (n : Nat) (g : Graph) (budget : g.1.length < n) :
    step (step^[n] g) = step^[n] g := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    cases seen : scan g with
    | none =>
      have fixed := (step_same_iff g).mpr seen
      rw [Function.iterate_fixed fixed,fixed]
    | some t =>
      rw [Function.iterate_succ_apply]
      have drop := (scan_progress seen).2.2
      apply ih
      simpa only [step,seen,Option.getD_some] using drop.trans_le (Nat.lt_succ_iff.mp budget)

def run (g : Graph) : Graph := step^[g.1.length+1] (PairQuotient.normalize g)

theorem run_exact (g : Graph) : Colourable (run g) 3 ↔ Colourable g 3 := by
  have keep (n : Nat) : Colourable (step^[n] (PairQuotient.normalize g)) 3 ↔ Colourable (PairQuotient.normalize g) 3 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_exact _).trans ih
  exact (keep _).trans (PairQuotient.normalize_exact _ 3)

theorem run_exhausted (g : Graph) : scan (run g) = none :=
  (step_same_iff _).mp (stable_after _ _ (Nat.lt_succ_self _))

theorem run_eliminates {g : Graph} {e : Edge} {r : List Nat} {hole : Nat} {move : Nat → Nat}
    (small : hole < 22) (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch (run g) e r) move)
    (first : move 0 = e.1) (last : move 22 = e.2) :
    TileMatcher.meeting (run g,e,r) = false :=
  Bool.eq_false_iff.mpr fun ready => scan_complete small ready shape first last (run_exhausted g)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev Es := encList E
private abbrev H := TileKeys.encNetwork
private abbrev S := encOption H
private abbrev O := encOption encBool

theorem step_poly : ComputableInPolyTime step H H :=
  optionGetDWithInput scan_poly (id' (encIn := H))

private theorem within_size {base r : Graph} (inside : PairQuotient.Within base (some r)) :
    (H r).length ≤ (H (base.1,PairQuotient.pool base.1)).length := by
  obtain ⟨names,edges⟩ := inside r rfl
  have a := length_encList_sublist N names
  have b := length_encList_sublist E edges
  change (V r.1).length ≤ (V base.1).length at a
  change (Es r.2).length ≤ (Es (PairQuotient.pool base.1)).length at b
  change ((encPair V Es) r).length ≤ ((encPair V Es) (base.1,PairQuotient.pool base.1)).length
  simp only [length_encPair]
  omega

theorem run_poly : ComputableInPolyTime run H H := by
  let counter := unary_add' ((length_list N).comp (fst V Es)) (const (encOut := encUnary) 1)
  let bound := (fst V Es).prod (PairQuotient.pool_poly.comp (fst V Es))
  let tick := step_poly.comp (snd H H)
  exact (iterateWith_spec (step := fun _ st => step st) (id' (encIn := H)) counter PairQuotient.normalize_poly tick
    (fun g _ s => PairQuotient.Within g (some s)) PairQuotient.initial_within (fun _ _ _ _ h => step_within h)
    (size := fun g => (H (g.1,PairQuotient.pool g.1)).length) bound.polyBounded_length
    (fun _ _ _ _ h => within_size h)).1

def reduceCNF (cap : Nat) (f : CNF Nat) : Option Graph :=
  SequentialPeel.run cap (run (OnePortPeel.run (OrientationFeedback.compile f)))

theorem reduce_cnf_exact (cap : Nat) (f : CNF Nat) :
    PairQuotient.Feasible (reduceCNF cap f) ↔ f.Satisfiable :=
  (SequentialPeel.run_exact cap _).trans ((run_exact _).trans
    ((OnePortPeel.run_exact _).trans (OrientationFeedback.compile_exact f)))

attribute [local irreducible] SequentialPeel.run run OnePortPeel.run OrientationFeedback.compile in
theorem reduce_cnf_poly (cap : Nat) : ComputableInPolyTime (reduceCNF cap) encCNF S :=
  (SequentialPeel.run_poly cap).comp (run_poly.comp (OnePortPeel.run_poly.comp OrientationFeedback.compile_poly))

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := SequentialPeel.classify (reduceCNF cap f)

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := (SequentialPeel.classify_exact found).trans (reduce_cnf_exact cap f)

attribute [local irreducible] reduceCNF SequentialPeel.classify in
theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF O :=
  SequentialPeel.classify_poly.comp (reduce_cnf_poly cap)

end CanonicalResidual.ColourApexFold.TileScan
