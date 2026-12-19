import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Colourable Proper adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 14500
set_option maxHeartbeats 3200000

abbrev Test := Bool × Edge
abbrev Input := CNF Nat × List Test
abbrev State := Input × List Test

def atomOf (t : Test) : Nat := atom t.1 t.2.1 t.2.2

def other (t : Test) : Test := (!t.1,t.2)

def units (ts : List Test) : CNF Nat := ts.map fun t => [(atomOf t,true)]

def targets (g : ColourGraph) : List Test :=
  ((StarHorn.pairs g.1.dedup).flatMap fun e => [(false,e),(true,e)]).dedup

def setup (g : ColourGraph) : Input := (board g,targets g)

def formula (s : State) : CNF Nat := s.1.1 ++ units s.2

def negateTest (b : CNF Nat) (t : Test) : CNF Nat :=
  [(atomOf (other t),true)] :: b

def acceptsFact (b : CNF Nat) (prior : List Test) (t : Test) : Bool :=
  prior.contains t || !HornSAT.solve (negateTest b t)

def step (s : State) : List Test :=
  let b := formula s
  if HornSAT.solve b then s.1.2.filter (acceptsFact b s.2) else s.2

def advance (p : Input) (ts : List Test) : List Test := step (p,ts)

def rounds (p : Input) (n : Nat) : List Test := (advance p)^[n] []

def learned (p : Input) : List Test := rounds p (p.2.length+1)

theorem formula_eval {s : State} {v : Nat → Bool} :
    (formula s).eval v = true ↔ s.1.1.eval v = true ∧ ∀ t ∈ s.2, v (atomOf t) = true := by
  rw [formula,CNF.eval_append,Bool.and_eq_true]
  refine and_congr_right' ?_
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro valid t used
    have yes := valid _ (List.mem_map_of_mem (f := fun t => [(atomOf t,true)]) used)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using yes
  · intro valid r used
    obtain ⟨t,tin,rfl⟩ := List.mem_map.mp used
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using valid t tin

theorem negate_eval {b : CNF Nat} {t : Test} {v : Nat → Bool} :
    (negateTest b t).eval v = true ↔ v (atomOf (other t)) = true ∧ b.eval v = true := by
  simp [negateTest,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.and_eq_true]

private theorem emit_unit_horn (t : Test) : Clause.IsHorn ([(atomOf t,true)] : Clause Nat) := by
  simp [Clause.IsHorn]

theorem formula_horn {s : State} (h : s.1.1.IsHorn) : (formula s).IsHorn := by
  intro c used
  rcases List.mem_append.mp used with base | new
  · exact h c base
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp new
    exact emit_unit_horn t

theorem negate_horn {b : CNF Nat} (h : b.IsHorn) (t : Test) : (negateTest b t).IsHorn := by
  intro r used
  rcases List.mem_cons.mp used with rfl | old
  · exact emit_unit_horn (other t)
  · exact h r old

theorem opposite_valuation {paint : Nat → Color} {t : Test}
    (missed : valuation paint (atomOf t) ≠ true) : valuation paint (atomOf (other t)) = true := by
  rcases t with ⟨kind,u,v⟩
  cases kind
  · exact (different_bit _ _ _).mpr (fun eq => missed ((equal_bit _ _ _).mpr eq))
  · classical
    exact (equal_bit _ _ _).mpr (not_not.mp (fun diff => missed ((different_bit _ _ _).mpr diff)))

theorem learned_fact_sound {g : ColourGraph} {ts : List Test} {paint : Nat → Color}
    (scope : Scoped g) (proper : Proper g paint)
    (prior : ∀ t ∈ ts, valuation paint (atomOf t) = true)
    (t : Test) (accepted : acceptsFact (formula (setup g,ts)) ts t = true) :
    valuation paint (atomOf t) = true := by
  rcases Bool.or_eq_true_iff.mp accepted with old | failed
  · exact prior t (List.contains_iff_mem.mp old)
  · by_contra missing
    let b := formula (setup g,ts)
    have model : b.eval (valuation paint) = true :=
      formula_eval.mpr ⟨proper_models_board scope proper,prior⟩
    have accepted := (HornSAT.solve_eq_true_iff (negateTest b t)).mpr
      ⟨negate_horn (formula_horn (board_horn g)) t,
        ⟨valuation paint,negate_eval.mpr ⟨opposite_valuation missing,model⟩⟩⟩
    change (!HornSAT.solve (negateTest b t)) = true at failed
    rw [accepted] at failed
    cases failed

theorem rounds_sound {g : ColourGraph} (scope : Scoped g) {paint : Nat → Color} (proper : Proper g paint)
    (n : Nat) : ∀ t ∈ rounds (setup g) n, valuation paint (atomOf t) = true := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    intro t used
    change t ∈ step (setup g,rounds (setup g) n) at used
    simp only [step] at used
    split at used
    · exact learned_fact_sound scope proper ih t (List.mem_filter.mp used).2
    · exact ih t used

theorem advance_sublist {p : Input} {ts : List Test} (sub : ts.Sublist p.2) :
    (advance p ts).Sublist p.2 := by
  simp only [advance,step]
  split
  · exact List.filter_sublist
  · exact sub

theorem rounds_sublist (p : Input) (n : Nat) : (rounds p n).Sublist p.2 := by
  induction n with
  | zero => exact List.nil_sublist _
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact advance_sublist ih

theorem advance_keeps {p : Input} {ts : List Test} (prior : ts ⊆ p.2) : ts ⊆ advance p ts := by
  intro t old
  simp only [advance,step]
  split
  · exact List.mem_filter.mpr ⟨prior old,Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr old))⟩
  · exact old

private theorem fixed_propagates (p : Input) {n m : Nat} (nm : n ≤ m)
    (stable : advance p (rounds p n) = rounds p n) :
    advance p (rounds p m) = rounds p m := by
  induction m, nm using Nat.le_induction with
  | base => exact stable
  | succ m _ ih =>
    have same : rounds p (m+1) = rounds p m := by
      rw [rounds,Function.iterate_succ_apply']
      exact ih
    rw [same]
    exact ih

theorem advance_includes {p : Input} {ts : List Test} (sub : ts.Sublist p.2) : ts.Sublist (advance p ts) := by
  simp only [advance,step]
  split
  · have unchanged : ts.filter (acceptsFact (formula (p,ts)) ts) = ts := by
      apply List.filter_eq_self.mpr
      intro t old
      exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr old))
    simpa only [unchanged] using sub.filter (acceptsFact (formula (p,ts)) ts)
  · exact List.Sublist.refl _

theorem learned_fixed (p : Input) : advance p (learned p) = learned p := by
  by_contra changed
  have grows (n : Nat) (within : n ≤ p.2.length+1) : n ≤ (rounds p n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have grow : rounds p n ≠ advance p (rounds p n) :=
        fun same => changed (fixed_propagates p (Nat.le_of_succ_le within) same.symm)
      have sub := advance_includes (rounds_sublist p n)
      have longer : (rounds p n).length < (advance p (rounds p n)).length := by
        by_contra no
        exact grow (sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt no)))
      rw [rounds,Function.iterate_succ_apply']
      exact (Nat.succ_le_succ (ih (Nat.le_of_succ_le within))).trans longer
  have huge := grows (p.2.length+1) (Nat.le_refl _)
  have upper := (rounds_sublist p (p.2.length+1)).length_le
  omega

def finish (g : ColourGraph) : CNF Nat :=
  let p := setup g
  formula (p,learned p)

def knownFacts (b : CNF Nat) : List Nat := HornSAT.forced b (b.numVars+1)

def extraEdges (g : ColourGraph) (known : List Nat) : List Edge :=
  (StarHorn.pairs g.1.dedup).filter fun e => known.contains (atom true e.1 e.2)

def transfer (g : ColourGraph) (known : List Nat) : ColourGraph :=
  let rep := representative g known
  ((g.1.map rep).dedup,(g.2 ++ extraEdges g known).map fun e => (rep e.1,rep e.2))

def reduce (g : ColourGraph) : Option ColourGraph :=
  let b := finish g
  if HornSAT.solve b then some (transfer g (knownFacts b)) else none

theorem finish_horn (g : ColourGraph) : (finish g).IsHorn :=
  formula_horn (board_horn g)

theorem finish_models {g : ColourGraph} (scope : Scoped g) {paint : Nat → Color}
    (proper : Proper g paint) : (finish g).eval (valuation paint) = true :=
  formula_eval.mpr ⟨proper_models_board scope proper,rounds_sound scope proper _⟩

theorem forced_preserves_relation {g : ColourGraph} {paint : Nat → Color} (scope : Scoped g)
    (proper : Proper g paint) {key : Nat}
    (known : (knownFacts (finish g)).contains key = true) : valuation paint key = true := by
  have lower := HornSAT.assignment_le_of_eval (finish_horn g) (finish_models scope proper) key
  change HornSAT.assignment (finish g) key = true at known
  rw [known] at lower
  cases value : valuation paint key with
  | false => exact ((by decide : ¬ true ≤ false) (value ▸ lower)).elim
  | true => rfl

theorem transfer_exact_with {g : ColourGraph} {known : List Nat} (scope : Scoped g)
    (sound : ∀ {paint : Nat → Color}, Proper g paint → ∀ {key}, known.contains key = true →
      valuation paint key = true) :
    Colourable (transfer g known) 3 ↔ Colourable g 3 := by
  let rep := representative g known
  constructor
  · rintro ⟨p,proper⟩
    refine ⟨p ∘ rep,?_⟩
    intro u hu v hv link
    have adjacentRep : ColourApexFold.adjacent (transfer g known) (rep u) (rep v) = true :=
      adjacent_iff.mpr ((adjacent_iff.mp link).imp
        (fun old => List.mem_map_of_mem (List.mem_append_left _ old))
        (fun old => List.mem_map_of_mem (List.mem_append_left _ old)))
    exact proper _ (List.mem_dedup.mpr (List.mem_map_of_mem hu)) _
      (List.mem_dedup.mpr (List.mem_map_of_mem hv)) adjacentRep
  · rintro ⟨paint,proper⟩
    have colours (v : Nat) : paint (rep v) = paint v := by
      unfold rep representative
      cases h : g.1.find? (fun u => known.contains (atom false u v)) with
      | none => rfl
      | some u =>
        have flag := List.find?_some h
        change known.contains (atom false u v) = true at flag
        exact (equal_bit _ _ _).mp (sound proper flag)
    have direct {u v : Nat} (used : (u,v) ∈ (transfer g known).2) : paint u ≠ paint v := by
      obtain ⟨e,original,eq⟩ := List.mem_map.mp used
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      change paint (rep e.1) ≠ paint (rep e.2)
      rw [colours,colours]
      rcases List.mem_append.mp original with edge | inferred
      · exact proper _ (scope e edge).1 _ (scope e edge).2 (adjacent_iff.mpr (Or.inl edge))
      · exact (different_bit _ _ _).mp (sound proper (List.mem_filter.mp inferred).2)
    refine ⟨paint,?_⟩
    intro u _ v _ link
    exact (adjacent_iff.mp link).elim direct (fun back => (direct back).symm)

theorem transfer_exact {g : ColourGraph} (scope : Scoped g) :
    Colourable (transfer g (knownFacts (finish g))) 3 ↔ Colourable g 3 :=
  transfer_exact_with scope (forced_preserves_relation scope)

theorem reduce_none_unsat {g : ColourGraph} (scope : Scoped g) (answer : reduce g = none) :
    ¬ Colourable g 3 := by
  intro sat
  obtain ⟨paint,proper⟩ := sat
  have yes := (HornSAT.solve_eq_true_iff (finish g)).mpr
    ⟨finish_horn g,⟨valuation paint,finish_models scope proper⟩⟩
  simp [reduce,yes] at answer

theorem reduce_exact {g h : ColourGraph} (scope : Scoped g) (answer : reduce g = some h) :
    Colourable h 3 ↔ Colourable g 3 := by
  simp only [reduce] at answer
  split at answer
  · obtain rfl := (Option.some.inj answer).symm
    exact transfer_exact scope
  · contradiction

def solveGraph (cap : Nat) (g : ColourGraph) : Option Bool :=
  (reduce g).elim (some false) (ThreePort.solveGraph (ThreePort.capped cap))

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

theorem solve_graph_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (answer : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveGraph at answer
  cases red : reduce g with
  | none =>
    have value : b = false := (Option.some.inj (by simpa [red] using answer)).symm
    rw [value]
    exact iff_of_false Bool.false_ne_true (reduce_none_unsat scope red)
  | some h =>
    exact (ThreePort.solve_graph_exact (ThreePort.capped_exact cap) (by simpa [red] using answer)).trans
      (reduce_exact scope red)

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool}
    (answer : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,hit⟩ := Option.bind_eq_some_iff.mp answer
  exact (solve_graph_exact cap (read_colour_checked read).2.1 hit).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe
