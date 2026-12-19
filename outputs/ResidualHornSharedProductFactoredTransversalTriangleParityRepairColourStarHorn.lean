import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourThreePortNative
import CslibFrontier.Computability.Complexity.Problems.HornSAT

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Proper Colourable adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

abbrev Triple := Nat × Nat × Nat
abbrev Rule := List Nat × Option Nat

def atom (different : Bool) (u v : Nat) : Nat :=
  Nat.pair (if different then 1 else 0) (Nat.pair u v)

def factsAt (v : Nat) : List Rule := [([],some (atom false v v)),([atom true v v],none)]

def across (e : Edge) : List Rule :=
  [([],some (atom true e.1 e.2)),([],some (atom true e.2 e.1))]

def symmetric (e : Edge) : List Rule :=
  [([atom false e.1 e.2],some (atom false e.2 e.1)),
   ([atom true e.1 e.2],some (atom true e.2 e.1))]

def triples (names : List Nat) : List Triple :=
  names.flatMap fun u => names.flatMap fun v => names.map fun w => (u,v,w)

def pairs (names : List Nat) : List Edge :=
  names.flatMap fun u => names.map fun v => (u,v)

def tripleRules (t : Triple) : List Rule :=
  [([atom false t.1 t.2.1,atom false t.2.1 t.2.2],some (atom false t.1 t.2.2)),
   ([atom false t.1 t.2.1,atom true t.2.1 t.2.2],some (atom true t.1 t.2.2))]

def hasStar (g : ColourGraph) (t : Triple) : Bool :=
  g.1.any fun v => adjacent g v t.1 && adjacent g v t.2.1 && adjacent g v t.2.2

def starRule (t : Triple) : Rule :=
  ([atom true t.1 t.2.1,atom true t.2.1 t.2.2],some (atom false t.1 t.2.2))

def rules (g : ColourGraph) : List Rule :=
  let ns := g.1.dedup
  let ts := triples ns
  ns.flatMap factsAt ++ (g.2.flatMap across ++ ((pairs ns).flatMap symmetric ++
    (ts.flatMap tripleRules ++ ((ts.filter (hasStar g)).map starRule))))

def emit (r : Rule) : Clause Nat :=
  (r.2.toList.map (fun v => (v,true))) ++ r.1.map (fun v => (v,false))

def board (g : ColourGraph) : CNF Nat :=
  (rules g).map emit

def Holds (a : Nat → Bool) (r : Rule) : Prop :=
  (∀ x ∈ r.1,a x = true) → ((r.2.map a).getD false) = true

theorem emit_exact (r : Rule) (a : Nat → Bool) : (emit r).eval a = true ↔ Holds a r := by
  rcases r with ⟨xs,k⟩
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,valid⟩ antecedent
    rcases List.mem_append.mp used with first | last
    · obtain ⟨h,found,rfl⟩ := List.mem_map.mp first
      cases k with
      | none => simp at found
      | some j =>
        have same : h = j := by simpa using found
        subst j
        exact valid
    · obtain ⟨x,seen,rfl⟩ := List.mem_map.mp last
      exact False.elim (Bool.noConfusion ((antecedent x seen).symm.trans valid))
  · intro closed
    by_cases all : ∀ x ∈ xs,a x = true
    · have result := closed all
      cases k with
      | none => contradiction
      | some head =>
        exact ⟨(head,true),List.mem_append_left _ (by simp),result⟩
    · push Not at all
      obtain ⟨x,seen,no⟩ := all
      exact ⟨(x,false),List.mem_append_right _ (List.mem_map_of_mem seen),Bool.eq_false_iff.mpr no⟩

theorem board_exact (g : ColourGraph) (a : Nat → Bool) :
    (board g).eval a = true ↔ ∀ r ∈ rules g,Holds a r := by
  rw [CNF.eval_eq_true_iff]
  refine ⟨fun valid r listed => (emit_exact r a).mp (valid _ (List.mem_map_of_mem listed)),?_⟩
  intro valid row used
  obtain ⟨r,listed,rfl⟩ := List.mem_map.mp used
  exact (emit_exact r a).mpr (valid r listed)

theorem board_horn (g : ColourGraph) : (board g).IsHorn := by
  intro row used
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp used
  rcases r with ⟨prereqs,head⟩
  cases head <;> simp [emit,Clause.IsHorn,List.filter_map,Function.comp_def]

theorem mem_pairs {ns : List Nat} {u v : Nat} : (u,v) ∈ pairs ns ↔ u ∈ ns ∧ v ∈ ns := by
  simp [pairs,List.mem_flatMap,List.mem_map]

theorem mem_triples {ns : List Nat} {u v w : Nat} :
    (u,v,w) ∈ triples ns ↔ u ∈ ns ∧ v ∈ ns ∧ w ∈ ns := by
  simp [triples,List.mem_flatMap,List.mem_map]

theorem has_star_exact {g : ColourGraph} {t : Triple} :
    hasStar g t = true ↔ ∃ v ∈ g.1,
      adjacent g v t.1 = true ∧ adjacent g v t.2.1 = true ∧ adjacent g v t.2.2 = true := by
  simp [hasStar,Bool.and_eq_true,and_assoc]

def valuation (paint : Nat → Color) (v : Nat) : Bool :=
  let code := v.unpair
  let ends := code.2.unpair
  if code.1 = 0 then paint ends.1 == paint ends.2
  else paint ends.1 != paint ends.2

theorem equal_bit (paint : Nat → Color) (u v : Nat) :
    valuation paint (atom false u v) = true ↔ paint u = paint v := by
  simp [valuation,atom,Nat.unpair_pair]

theorem different_bit (paint : Nat → Color) (u v : Nat) :
    valuation paint (atom true u v) = true ↔ paint u ≠ paint v := by
  simp [valuation,atom,Nat.unpair_pair,bne_iff_ne]

theorem two_edges_force {g : ColourGraph} {t : Triple} {paint : Nat → Color}
    (proper : Proper g paint) (live : t.1 ∈ g.1 ∧ t.2.1 ∈ g.1 ∧ t.2.2 ∈ g.1)
    (star : hasStar g t = true) (first : paint t.1 ≠ paint t.2.1)
    (last : paint t.2.1 ≠ paint t.2.2) : paint t.1 = paint t.2.2 := by
  obtain ⟨v,used,va,vb,vc⟩ := has_star_exact.mp star
  by_contra unequal
  have impossible (a b c d : Fin 3) : a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c → False := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  exact impossible _ _ _ _ first last unequal
    (proper v used _ live.1 va) (proper v used _ live.2.1 vb) (proper v used _ live.2.2 vc)

theorem proper_models_board {g : ColourGraph} (scope : Scoped g) {paint : Nat → Color}
    (proper : Proper g paint) : (board g).eval (valuation paint) = true := by
  apply (board_exact g _).mpr
  intro r present premise
  simp only [rules,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter] at present
  rcases present with initial | edge | symmetry | ternary | star
  · obtain ⟨v,_,listed⟩ := initial
    simp only [factsAt,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with same | loop
    · subst r
      exact (equal_bit _ _ _).mpr rfl
    · subst r
      exact False.elim ((different_bit _ _ _).mp (premise _ List.mem_cons_self) rfl)
  · obtain ⟨⟨u,v⟩,used,listed⟩ := edge
    have ends := scope (u,v) used
    have link := proper u ends.1 v ends.2 (adjacent_iff.mpr (Or.inl used))
    simp only [across,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · exact (different_bit _ _ _).mpr link
    · exact (different_bit _ _ _).mpr link.symm
  · obtain ⟨⟨u,v⟩,_,listed⟩ := symmetry
    simp only [symmetric,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · exact (equal_bit _ _ _).mpr ((equal_bit _ _ _).mp (premise _ List.mem_cons_self)).symm
    · exact (different_bit _ _ _).mpr ((different_bit _ _ _).mp (premise _ List.mem_cons_self)).symm
  · obtain ⟨⟨u,v,w⟩,_,listed⟩ := ternary
    simp only [tripleRules,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · have first := (equal_bit _ _ _).mp (premise _ List.mem_cons_self)
      have last := (equal_bit _ _ _).mp (premise _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact (equal_bit _ _ _).mpr (first.trans last)
    · have first := (equal_bit _ _ _).mp (premise _ List.mem_cons_self)
      have last := (different_bit _ _ _).mp (premise _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact (different_bit _ _ _).mpr (fun equal => last (first.symm.trans equal))
  · obtain ⟨⟨u,v,w⟩,⟨used,centre⟩,rfl⟩ := star
    have live := mem_triples.mp used
    have first := (different_bit _ _ _).mp (premise _ List.mem_cons_self)
    have last := (different_bit _ _ _).mp (premise _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (equal_bit _ _ _).mpr (two_edges_force proper
      ⟨List.mem_dedup.mp live.1,List.mem_dedup.mp live.2.1,List.mem_dedup.mp live.2.2⟩ centre first last)

def closure (g : ColourGraph) : List Nat :=
  let b := board g
  HornSAT.forced b (b.numVars+1)

def representative (g : ColourGraph) (known : List Nat) (v : Nat) : Nat :=
  (g.1.find? fun u => known.contains (atom false u v)).getD v

def contract (g : ColourGraph) : ColourGraph :=
  let known := closure g
  let rep := representative g known
  ((g.1.map rep).dedup,g.2.map fun e => (rep e.1,rep e.2))

def reduce (g : ColourGraph) : Option ColourGraph :=
  if HornSAT.solve (board g) then some (contract g) else none

theorem representative_keeps_colour {g : ColourGraph} (scope : Scoped g) {paint : Nat → Color}
    (proper : Proper g paint) (v : Nat) : paint (representative g (closure g) v) = paint v := by
  unfold representative
  cases found : g.1.find? (fun u => (closure g).contains (atom false u v)) with
  | none => rfl
  | some u =>
    have yes := (List.find?_some found)
    change HornSAT.assignment (board g) (atom false u v) = true at yes
    have lower := HornSAT.assignment_le_of_eval (board_horn g) (proper_models_board scope proper) (atom false u v)
    rw [yes] at lower
    have value : valuation paint (atom false u v) = true := by
      cases value : valuation paint (atom false u v) with
      | false => exact ((by decide : ¬ true ≤ false) (value ▸ lower)).elim
      | true => rfl
    exact (equal_bit _ _ _).mp value

theorem contract_exact {g : ColourGraph} (scope : Scoped g) :
    Colourable (contract g) 3 ↔ Colourable g 3 := by
  let rep := representative g (closure g)
  constructor
  · rintro ⟨p,proper⟩
    refine ⟨p ∘ rep,?_⟩
    intro u hu v hv edge
    have link : adjacent (contract g) (rep u) (rep v) = true := adjacent_iff.mpr
      ((adjacent_iff.mp edge).imp List.mem_map_of_mem List.mem_map_of_mem)
    exact proper _ (List.mem_dedup.mpr (List.mem_map_of_mem hu)) _
      (List.mem_dedup.mpr (List.mem_map_of_mem hv)) link
  · rintro ⟨p,proper⟩
    refine ⟨p,?_⟩
    have direct (u v : Nat) (edge : (u,v) ∈ (contract g).2) : p u ≠ p v := by
      obtain ⟨e,used,eq⟩ := List.mem_map.mp edge
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [representative_keeps_colour scope proper,representative_keeps_colour scope proper]
      exact proper _ (scope e used).1 _ (scope e used).2 (adjacent_iff.mpr (Or.inl used))
    intro u _ v _ edge
    rcases adjacent_iff.mp edge with forward | backward
    · exact direct _ _ forward
    · exact (direct _ _ backward).symm

theorem reduce_none_unsat {g : ColourGraph} (scope : Scoped g) (answer : reduce g = none) :
    ¬ Colourable g 3 := by
  rintro ⟨p,proper⟩
  have horn : HornSAT.solve (board g) = true :=
    (HornSAT.solve_eq_true_iff _).mpr ⟨board_horn g,⟨p |> valuation,proper_models_board scope proper⟩⟩
  simp [reduce,horn] at answer

theorem reduce_some_exact {g h : ColourGraph} (scope : Scoped g) (answer : reduce g = some h) :
    Colourable h 3 ↔ Colourable g 3 := by
  unfold reduce at answer
  split at answer
  · obtain rfl := (Option.some.inj answer).symm
    exact contract_exact scope
  · contradiction

def solveGraph (cap : Nat) (g : ColourGraph) : Option Bool :=
  (reduce g).elim (some false) (ThreePort.solveGraph (ThreePort.capped cap))

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

theorem solve_graph_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (answer : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveGraph at answer
  cases reduced : reduce g with
  | none =>
    have value : b = false := (Option.some.inj (by simpa [reduced] using answer)).symm
    rw [value]
    exact iff_of_false Bool.false_ne_true (reduce_none_unsat scope reduced)
  | some h =>
    exact (ThreePort.solve_graph_exact (ThreePort.capped_exact cap) (by simpa [reduced] using answer)).trans
      (reduce_some_exact scope reduced)

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool}
    (answer : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,reply⟩ := Option.bind_eq_some_iff.mp answer
  exact (solve_graph_exact cap (read_colour_checked read).2.1 reply).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn
