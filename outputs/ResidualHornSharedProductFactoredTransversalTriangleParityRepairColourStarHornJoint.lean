import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornProbeNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Proper Colourable)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 15500
set_option maxHeartbeats 4100000

abbrev Query := Test × Test

def combinations (ts : List Test) : List Query :=
  ts.flatMap fun u => ts.map fun v => (u,v)

theorem mem_combinations {ts : List Test} {a b : Test} :
    (a,b) ∈ combinations ts ↔ a ∈ ts ∧ b ∈ ts := by
  simp [combinations,List.mem_flatMap,List.mem_map]

def trial (b : CNF Nat) (q : Query) : CNF Nat :=
  units [q.1,q.2] ++ b

def rejects (b : CNF Nat) (q : Query) : Bool := !HornSAT.solve (trial b q)

def denial (q : Query) : Clause Nat := [(atomOf q.1,false),(atomOf q.2,false)]

def implication (q : Query) : Clause Nat := [(atomOf (other q.2),true),(atomOf q.1,false)]

def compiled (g : ColourGraph) : CNF Nat :=
  let b := board g
  b ++ ((combinations (targets g)).filter (rejects b)).map implication

def setup (g : ColourGraph) : Input := (compiled g,targets g)

def finish (g : ColourGraph) : CNF Nat :=
  let p := setup g
  formula (p,learned p)

def reduce (g : ColourGraph) : Option ColourGraph :=
  let f := finish g
  if HornSAT.solve f then some (transfer g (knownFacts f)) else none

def solveGraph (cap : Nat) (g : ColourGraph) : Option Bool :=
  (reduce g).elim (some false) (ThreePort.solveGraph (ThreePort.capped cap))

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

theorem trial_exact {b : CNF Nat} {q : Query} {v : Nat → Bool} :
    (trial b q).eval v = true ↔ v (atomOf q.1) = true ∧ v (atomOf q.2) = true ∧ b.eval v = true := by
  simp [trial,units,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.and_eq_true]

theorem trial_horn {b : CNF Nat} (horn : b.IsHorn) (q : Query) : (trial b q).IsHorn := by
  intro c used
  rcases List.mem_append.mp used with left | known
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    simp [Clause.IsHorn]
  · exact horn c known

theorem denial_exact {q : Query} {v : Nat → Bool} :
    (denial q).eval v = true ↔ ¬ (v (atomOf q.1) = true ∧ v (atomOf q.2) = true) := by
  cases eq₁ : v (atomOf q.1) <;> cases eq₂ : v (atomOf q.2) <;>
    simp [denial,Clause.eval_cons,Clause.eval_nil,Literal.eval,eq₁,eq₂]

theorem implication_exact {q : Query} {v : Nat → Bool} :
    (implication q).eval v = true ↔ (v (atomOf q.1) = true → v (atomOf (other q.2)) = true) := by
  cases eq₁ : v (atomOf q.1) <;> cases eq₂ : v (atomOf (other q.2)) <;>
    simp [implication,Clause.eval_cons,Clause.eval_nil,Literal.eval,eq₁,eq₂]

theorem rejected_denial_already_entailed {b : CNF Nat} {q : Query} (horn : b.IsHorn)
    (failed : rejects b q = true) {v : Nat → Bool} (model : b.eval v = true) :
    (denial q).eval v = true := by
  apply denial_exact.mpr
  rintro ⟨first,second⟩
  have can := (HornSAT.solve_eq_true_iff _).mpr
    ⟨trial_horn horn q,v,trial_exact.mpr ⟨first,second,model⟩⟩
  simp only [rejects,can,Bool.not_true,Bool.false_eq_true] at failed

theorem learned_implication_sound {b : CNF Nat} {q : Query} (horn : b.IsHorn)
    (failed : rejects b q = true) {paint : Nat → Color} (model : b.eval (valuation paint) = true) :
    (implication q).eval (valuation paint) = true := by
  apply implication_exact.mpr
  intro first
  apply opposite_valuation
  intro second
  exact (denial_exact.mp (rejected_denial_already_entailed horn failed model)) ⟨first,second⟩

theorem compiled_horn (g : ColourGraph) : (compiled g).IsHorn := by
  intro c used
  rcases List.mem_append.mp used with base | extra
  · exact board_horn g c base
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp extra
    simp [implication,Clause.IsHorn]

theorem compiled_models {g : ColourGraph} (scope : Scoped g) {paint : Nat → Color}
    (proper : Proper g paint) : (compiled g).eval (valuation paint) = true := by
  rw [compiled,CNF.eval_append,Bool.and_eq_true]
  constructor
  · exact proper_models_board scope proper
  · rw [CNF.eval_eq_true_iff]
    intro c used
    obtain ⟨q,chosen,rfl⟩ := List.mem_map.mp used
    exact learned_implication_sound (board_horn g) (List.mem_filter.mp chosen).2
      (proper_models_board scope proper)

theorem compiled_carries_implication {g : ColourGraph} {q : Query}
    (listed : q ∈ combinations (targets g)) (failed : rejects (board g) q = true) {v : Nat → Bool}
    (accepted : (compiled g).eval v = true) :
    v (atomOf q.1) = true → v (atomOf (other q.2)) = true := by
  rw [CNF.eval_eq_true_iff] at accepted
  exact implication_exact.mp (accepted _
    (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,failed⟩))))

private theorem probe_rounds_models {p : Input} (horn : p.1.IsHorn) {paint : Nat → Color}
    (model : p.1.eval (valuation paint) = true) (n : Nat) :
    ∀ t ∈ rounds p n, valuation paint (atomOf t) = true := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    intro t used
    change t ∈ step (p,rounds p n) at used
    simp only [step] at used
    split at used
    · have checked := (List.mem_filter.mp used).2
      rcases Bool.or_eq_true_iff.mp checked with old | failed
      · exact ih t (List.contains_iff_mem.mp old)
      · by_contra no
        let s : State := (p,rounds p n)
        have live := (formula_eval (s := s)).mpr ⟨model,ih⟩
        have yes := (HornSAT.solve_eq_true_iff (negateTest (formula s) t)).mpr
          ⟨negate_horn (formula_horn horn) t,valuation paint,negate_eval.mpr ⟨opposite_valuation no,live⟩⟩
        change (!HornSAT.solve (negateTest (formula s) t)) = true at failed
        rw [yes] at failed
        cases failed
    · exact ih _ used

theorem finish_horn (g : ColourGraph) : (finish g).IsHorn :=
  formula_horn (compiled_horn g)

theorem finish_models {g : ColourGraph} (scope : Scoped g) {paint : Nat → Color}
    (proper : Proper g paint) : (finish g).eval (valuation paint) = true :=
  formula_eval.mpr ⟨compiled_models scope proper,probe_rounds_models (compiled_horn g)
    (compiled_models scope proper) _⟩

theorem reduce_exact {g h : ColourGraph} (scope : Scoped g) (hit : reduce g = some h) :
    Colourable h 3 ↔ Colourable g 3 := by
  simp only [reduce] at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    apply Probe.transfer_exact_with scope
    intro paint proper key seen
    change HornSAT.assignment (finish g) key = true at seen
    have less := HornSAT.assignment_le_of_eval (finish_horn g) (finish_models scope proper) key
    rw [seen] at less
    cases value : valuation paint key with
    | false => exact ((by decide : ¬ true ≤ false) (value ▸ less)).elim
    | true => rfl
  · contradiction

theorem reduce_unsat {g : ColourGraph} (scope : Scoped g) (hit : reduce g = none) :
    ¬ Colourable g 3 := by
  rintro ⟨paint,proper⟩
  have yes := (HornSAT.solve_eq_true_iff (finish g)).mpr ⟨finish_horn g,valuation paint,finish_models scope proper⟩
  simp [reduce,yes] at hit

theorem solve_graph_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (hit : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveGraph at hit
  cases h : reduce g with
  | none =>
    have value : b = false := (Option.some.inj (by simpa [h] using hit)).symm
    rw [value]
    exact iff_of_false Bool.false_ne_true (reduce_unsat scope h)
  | some out =>
    exact (ThreePort.solve_graph_exact (ThreePort.capped_exact cap) (by simpa [h] using hit)).trans (reduce_exact scope h)

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,checked⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_graph_exact cap (read_colour_checked read).2.1 checked).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint
