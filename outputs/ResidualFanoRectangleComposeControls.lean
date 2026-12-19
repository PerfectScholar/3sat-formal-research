import ResidualFanoRectangleComposeNative
import ResidualFanoRectangleAutoControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Compose.Controls

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (pieces)
open Auto.Controls (first second twoDisjoint separate_decisions)
open BinaryTorsoPath

set_option maxHeartbeats 2750000
set_option maxRecDepth 8500

def connected : CNF Nat := Overlap.link 4 14 ++ twoDisjoint

def oppositePins : CNF Nat := [[(4,false)],[(14,true)]] ++ connected

theorem disjoint_collapses_before_search :
    (pieces twoDisjoint).length = 2 ∧ independent twoDisjoint = some true ∧ run twoDisjoint = some true := by
  have count : (pieces twoDisjoint).length = 2 := by decide +kernel
  have pieceSides : ∀ p ∈ pieces twoDisjoint,p.2 = first ∨ p.2 = second := by decide +kernel
  have each p (hp : p ∈ pieces twoDisjoint) : (localSolve p.2).isSome = true := by
    rcases pieceSides p hp with h | h
    · rw [h,local_preserves separate_decisions.1]
      rfl
    · rw [h,local_preserves separate_decisions.2]
      rfl
  have found := independent_defined each
  have known : independent twoDisjoint = some true := by
    cases ans : independent twoDisjoint with
    | none => simp [ans] at found
    | some b =>
      rw [(independent_exact ans).mpr Auto.Controls.two_disjoint_rectangles_escape_one_fold.1]
  exact ⟨count,known,by simp [run,known]⟩

theorem binary_connector_joins_parts :
    (pieces connected).length = 1 ∧ (Articulation.arms (connected,4)).length = 2 := by
  decide +kernel

private theorem fromLocalFrame {base : CNF Nat} (binary : LocalBinary.Binary base)
    (k : Core) (p : Ports) (nonempty : active p = true) :
    (localSolve (source base k p)).isSome = true := by
  obtain ⟨b,hit,_⟩ := Auto.run_family_decided binary k nonempty
  rw [local_preserves hit]
  rfl

private theorem leftArm (b : Bool) : (localSolve (Articulation.withValue (first,4) b)).isSome = true := by
  have width : LocalBinary.Binary [[(4,b)]] := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact Nat.le_succ 1
  exact fromLocalFrame width ((0,1,2),3) ([4],[5],[6]) (by decide +kernel)

private theorem rightArm (b : Bool) {base : CNF Nat} (binary : LocalBinary.Binary base) :
    (localSolve (Articulation.withValue (base ++ second,4) b)).isSome = true := by
  have width : LocalBinary.Binary ([(4,b)] :: base) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact Nat.le_succ 1
    · exact binary r h
  exact fromLocalFrame width ((10,11,12),13) ([14],[15],[16]) (by decide +kernel)

private theorem joinedEveryArm (g : CNF Nat) (used : g ∈ Articulation.arms (connected,4)) (b : Bool) :
    (localSolve (Articulation.withValue (g,4) b)).isSome = true := by
  have known : ∀ x ∈ Articulation.arms (connected,4), x = first ∨ x = Overlap.link 4 14 ++ second := by
    decide +kernel
  rcases known g used with h | h
  · simpa only [h] using leftArm b
  · simpa only [h] using rightArm b (base := Overlap.link 4 14) (by
      change ∀ r ∈ Overlap.link 4 14,r.length ≤ 2
      decide +kernel)

private theorem pinnedEveryArm (g : CNF Nat) (used : g ∈ Articulation.arms (oppositePins,4)) (b : Bool) :
    (localSolve (Articulation.withValue (g,4) b)).isSome = true := by
  have known : ∀ x ∈ Articulation.arms (oppositePins,4),
      x = first ∨ x = ([[(14,true)]] ++ Overlap.link 4 14) ++ second := by
    decide +kernel
  rcases known g used with h | h
  · simpa only [h] using leftArm b
  · simpa only [h] using rightArm b (base := [[(14,true)]] ++ Overlap.link 4 14) (by
      change ∀ r ∈ [[(14,true)]] ++ Overlap.link 4 14,r.length ≤ 2
      decide +kernel)

private theorem joinedSat : connected.Satisfiable :=
  ⟨fun v => decide (v < 4 ∨ (10 ≤ v ∧ v < 14)),by decide +kernel⟩

private theorem pinnedUnsat : ¬ oppositePins.Satisfiable := by
  rintro ⟨a,model⟩
  simp only [oppositePins,connected,CNF.eval_append,Bool.and_eq_true] at model
  have pins := (CNF.eval_eq_true_iff ..).mp model.1
  have firstPin : a 4 = false := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (pins [(4,false)] (by decide +kernel))
  have secondPin : a 14 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (pins [(14,true)] (by decide +kernel))
  have equal := (Overlap.link_exact a 4 14).mp model.2.1
  simp [firstPin,secondPin] at equal

theorem connector_fixed_value_decisions :
    port (connected,4) = some true ∧ port (oppositePins,4) = some false := by
  have together := port_defined (q := (connected,4)) joinedEveryArm
  have contrary := port_defined (q := (oppositePins,4)) pinnedEveryArm
  constructor
  · cases fixed : port (connected,4) with
    | none => simp [fixed] at together
    | some b => rw [(port_exact fixed).mpr joinedSat]
  · cases fixed : port (oppositePins,4) with
    | none => simp [fixed] at contrary
    | some b => rw [Bool.eq_false_iff.mpr (fun yes => pinnedUnsat ((port_exact fixed).mp yes))]

theorem automatic_binary_connector_decisions :
    run connected = some true ∧ run oppositePins = some false := by
  have live : 4 ∈ connected.distinctVars := by decide +kernel
  have pinned : 4 ∈ oppositePins.distinctVars := by decide +kernel
  exact ⟨run_preserves_port live connector_fixed_value_decisions.1,
    run_preserves_port pinned connector_fixed_value_decisions.2⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Compose.Controls
