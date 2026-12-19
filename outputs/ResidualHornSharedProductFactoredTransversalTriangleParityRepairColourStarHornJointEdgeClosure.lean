import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointExtension
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornControls

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Proper Colourable adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 17000
set_option maxHeartbeats 2400000

/-- Insert an actual edge so the augmented endpoints also participate in star rules. -/
def closeEdge (g : ColourGraph) (e : Edge) : ColourGraph := (g.1,e::g.2)

def refutesEdge (g : ColourGraph) (e : Edge) : Bool :=
  !HornSAT.solve (Joint.finish (closeEdge g e))

def eligible (g : ColourGraph) (e : Edge) : Bool :=
  decide (e.1 < e.2) && !adjacent g e.1 e.2

def pool (g : ColourGraph) : List Edge := pairs g.1.dedup

def selected (g : ColourGraph) : List Edge :=
  ((pool g).filter (eligible g)).filter (refutesEdge g)

def equations (g : ColourGraph) : List Test := (selected g).map (false,·)

def facts (g : ColourGraph) : CNF Nat := board g ++ units (equations g)

def reduce (g : ColourGraph) : Option ColourGraph :=
  let f := facts g
  if HornSAT.solve f then some (transfer g (knownFacts f)) else none

def solveReduced (cap : Nat) (g : ColourGraph) : Option Bool :=
  (reduce g).elim (some false) (Joint.solveGraph cap)

def solveGraph (cap : Nat) (g : ColourGraph) : Option Bool :=
  (solveReduced cap g).orElse (fun _ => Joint.solveGraph cap g)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

theorem edge_forces_equality {g : ColourGraph} {e : Edge} (scope : Scoped g)
    (left : e.1 ∈ g.1) (right : e.2 ∈ g.1) (bad : refutesEdge g e = true)
    {p : Nat → Color} (proper : Proper g p) : p e.1 = p e.2 := by
  by_contra distinct
  have extended : Scoped (closeEdge g e) := by
    intro f used
    rcases List.mem_cons.mp used with rfl | edge
    · exact ⟨left,right⟩
    · exact scope f edge
  have extension : Proper (closeEdge g e) p := by
    intro u hu v hv seen
    have direct {x y : Nat} (hx : x ∈ g.1) (hy : y ∈ g.1)
        (used : (x,y) ∈ (closeEdge g e).2) : p x ≠ p y := by
      rcases List.mem_cons.mp used with same | old
      · exact fun eq => distinct ((congrArg (fun a : Edge => p a.1) same).symm.trans
          (eq.trans (congrArg (fun a : Edge => p a.2) same)))
      · exact proper x hx y hy (adjacent_iff.mpr (Or.inl old))
    exact (adjacent_iff.mp seen).elim (direct hu hv) (fun edge => (direct hv hu edge).symm)
  have yes := (HornSAT.solve_eq_true_iff _).mpr ⟨Joint.finish_horn _,valuation p,
    Joint.finish_models extended extension⟩
  simp [refutesEdge,yes] at bad

theorem mem_selected {g : ColourGraph} {e : Edge} :
    e ∈ selected g ↔ e.1 ∈ g.1 ∧ e.2 ∈ g.1 ∧
      e.1 < e.2 ∧ adjacent g e.1 e.2 = false ∧ refutesEdge g e = true := by
  rcases e with ⟨u,v⟩
  simp [selected,pool,mem_pairs,eligible,Bool.and_eq_true,and_assoc,and_left_comm,and_comm]

theorem equations_sound {g : ColourGraph} (scope : Scoped g) {p : Nat → Color}
    (proper : Proper g p) {t : Test} (listed : t ∈ equations g) : valuation p (atomOf t) = true := by
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp listed
  obtain ⟨left,right,_,_,bad⟩ := mem_selected.mp found
  exact (equal_bit _ _ _).mpr (edge_forces_equality scope left right bad proper)

theorem facts_horn (g : ColourGraph) : (facts g).IsHorn :=
  formula_horn (s := ((board g,[]),equations g)) (board_horn g)

theorem facts_models {g : ColourGraph} (scope : Scoped g) {p : Nat → Color}
    (proper : Proper g p) : (facts g).eval (valuation p) = true :=
  (formula_eval (s := ((board g,[]),equations g))).mpr
    ⟨proper_models_board scope proper,fun _ used => equations_sound scope proper used⟩

private theorem least_board {g : ColourGraph} (accepts : HornSAT.solve (facts g) = true) :
    (board g).eval (HornSAT.assignment (facts g)) = true := by
  have model := (HornSAT.isLeast_assignment (facts_horn g) ((HornSAT.solve_eq_true_iff _).mp accepts).2).1
  exact (formula_eval (s := ((board g,[]),equations g)).mp model).1

theorem selected_in_least {g : ColourGraph} {e : Edge} (used : e ∈ selected g)
    (accepts : HornSAT.solve (facts g) = true) :
    (knownFacts (facts g)).contains (atom false e.1 e.2) = true := by
  have model := (HornSAT.isLeast_assignment (facts_horn g) ((HornSAT.solve_eq_true_iff _).mp accepts).2).1
  exact (formula_eval (s := ((board g,[]),equations g)).mp model).2 (false,e)
    (List.mem_map_of_mem used)

theorem reduce_exact {g h : ColourGraph} (scope : Scoped g) (hit : reduce g = some h) :
    Colourable h 3 ↔ Colourable g 3 := by
  simp only [reduce] at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    apply transfer_exact_with scope
    intro p proper key known
    change HornSAT.assignment (facts g) key = true at known
    have lower := HornSAT.assignment_le_of_eval (facts_horn g) (facts_models scope proper) key
    rw [known] at lower
    cases hp : valuation p key with
    | false => exact ((by decide : ¬ true ≤ false) (hp ▸ lower)).elim
    | true => rfl
  · cases hit

theorem reduce_refutes {g : ColourGraph} (scope : Scoped g) (hit : reduce g = none) :
    ¬ Colourable g 3 := by
  rintro ⟨p,proper⟩
  have yes := (HornSAT.solve_eq_true_iff _).mpr ⟨facts_horn _,valuation p,facts_models scope proper⟩
  simp [reduce,yes] at hit

theorem reduce_scoped {g h : ColourGraph} (scope : Scoped g) (hit : reduce g = some h) : Scoped h := by
  simp only [reduce] at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    intro edge found
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp found
    have live : e.1 ∈ g.1 ∧ e.2 ∈ g.1 := by
      rcases List.mem_append.mp used with before | learned
      · exact scope e before
      · have pair := mem_pairs.mp (List.mem_filter.mp learned).1
        exact ⟨List.mem_dedup.mp pair.1,List.mem_dedup.mp pair.2⟩
    exact ⟨List.mem_dedup.mpr (List.mem_map_of_mem live.1),
      List.mem_dedup.mpr (List.mem_map_of_mem live.2)⟩
  · cases hit

private theorem board_same_trans {g : ColourGraph} {v : Nat → Bool}
    (model : (board g).eval v = true) {a b c : Nat}
    (ha : a ∈ g.1) (hb : b ∈ g.1) (hc : c ∈ g.1)
    (ab : v (atom false a b) = true) (bc : v (atom false b c) = true) :
    v (atom false a c) = true := by
  have used : ([atom false a b,atom false b c],some (atom false a c)) ∈ rules g :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(a,b,c),mem_triples.mpr
        ⟨List.mem_dedup.mpr ha,List.mem_dedup.mpr hb,List.mem_dedup.mpr hc⟩,by simp [tripleRules]⟩))))
  exact (board_exact g v).mp model _ used (by simp [ab,bc])

theorem selected_representatives_agree {g : ColourGraph} {e : Edge} (used : e ∈ selected g)
    (accepts : HornSAT.solve (facts g) = true) :
    representative g (knownFacts (facts g)) e.1 = representative g (knownFacts (facts g)) e.2 := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ha,hb,_,_,_⟩ := mem_selected.mp used
  let v := HornSAT.assignment (facts g)
  have model : (board g).eval v = true := least_board accepts
  have link : v (atom false a b) = true := selected_in_least used accepts
  have reverse := board_same_symm model ha hb link
  have same {x : Nat} (hx : x ∈ g.1) : v (atom false x a) = v (atom false x b) :=
    Bool.eq_iff_iff.mpr ⟨fun xa => board_same_trans model hx ha hb xa link,
      fun xb => board_same_trans model hx hb ha xb reverse⟩
  have findEq : g.1.find? (fun x => v (atom false x a)) = g.1.find? (fun x => v (atom false x b)) :=
    List.find?_congr (fun x hx => same (x := x) hx)
  have present : (g.1.find? (fun x => v (atom false x a))).isSome = true :=
    List.find?_isSome.mpr ⟨a,ha,board_refl model ha⟩
  unfold representative
  change ((g.1.find? (fun x => v (atom false x a))).getD a) =
    ((g.1.find? (fun x => v (atom false x b))).getD b)
  rw [← findEq]
  cases found : g.1.find? (fun x => v (atom false x a)) with
  | none => simp [found] at present
  | some x => rfl

theorem reduce_strict_size {g h : ColourGraph} {e : Edge} (used : e ∈ selected g)
    (hit : reduce g = some h) : h.1.length < g.1.dedup.length := by
  simp only [reduce] at hit
  split at hit
  · rename_i accepts
    obtain rfl := (Option.some.inj hit).symm
    let rep := representative g (knownFacts (facts g))
    change ((g.1.map rep).dedup).length < g.1.dedup.length
    obtain ⟨left,right,strict,_,_⟩ := mem_selected.mp used
    let retained := g.1.dedup.filter (· != e.2)
    have same : rep e.1 = rep e.2 := selected_representatives_agree used accepts
    have subset : (g.1.map rep).dedup ⊆ retained.map rep := by
      intro x found
      obtain ⟨u,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
      by_cases eq : u = e.2
      · subst u
        rw [← same]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_dedup.mpr left,bne_iff_ne.mpr (Nat.ne_of_lt strict)⟩)
      · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_dedup.mpr live,bne_iff_ne.mpr eq⟩)
    have smaller : retained.length < g.1.dedup.length := List.length_filter_lt_length_iff_exists.mpr
      ⟨e.2,List.mem_dedup.mpr right,by simp⟩
    exact (List.Nodup.length_le_of_subset (List.nodup_dedup _) subset).trans_lt
      (by simpa only [List.length_map] using smaller)
  · cases hit

theorem solve_reduced_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (hit : solveReduced cap g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveReduced at hit
  cases reduced : reduce g with
  | none =>
    have value : b = false := (Option.some.inj (by simpa [reduced] using hit)).symm
    rw [value]
    exact iff_of_false Bool.false_ne_true (reduce_refutes scope reduced)
  | some h =>
    exact (Joint.solve_graph_exact cap (reduce_scoped scope reduced) (by simpa [reduced] using hit)).trans
      (reduce_exact scope reduced)

theorem solve_graph_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (hit : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveGraph at hit
  cases first : solveReduced cap g with
  | none => exact Joint.solve_graph_exact cap scope (by simpa [first] using hit)
  | some v => exact solve_reduced_exact cap scope (by simpa [first] using hit)

theorem solve_graph_keeps_answer (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (hit : Joint.solveGraph cap g = some b) : solveGraph cap g = some b := by
  unfold solveGraph
  cases first : solveReduced cap g with
  | none => simpa only [Option.orElse_none] using hit
  | some v =>
    have agrees : v = b := Bool.eq_iff_iff.mpr
      ((solve_reduced_exact cap scope first).trans (Joint.solve_graph_exact cap scope hit).symm)
    simp [agrees]

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,checked⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_graph_exact cap (read_colour_checked read).2.1 checked).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure
