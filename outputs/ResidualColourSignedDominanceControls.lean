import ResidualColourSignedDominanceNative
import ResidualColourSignedTwinsControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedDominance.Controls

open Erase (inspect erase)
open PairBoundary (Hue allows)
open Realize (node)
open SignedTwin (Boundary equality readBoundary)

set_option maxHeartbeats 8500000
set_option maxRecDepth 12000

def exterior : Graph :=
  (SignedTwin.Controls.outsideGraph.1,SignedTwin.Controls.outsideGraph.2 ++ [(0,4)])

def fixture (shared inner : Bool) : Graph :=
  Realize.make exterior ((if inner then [(0,1)] else []) ++ SignedTwin.Controls.bankSupports shared)

def boundary (shared inner : Bool) : Boundary := readBoundary (inspect (fixture shared inner,0))

theorem strict_containment :
    let b := boundary true false
    covers b (node 0) (node 1) = true ∧ covers b (node 1) (node 0) = false ∧
      SignedTwin.same b (node 0) (node 1) = false ∧
      rep b (node 0) = node 3 ∧ rep b (node 1) = node 3 := by decide +kernel

theorem equality_to_representative :
    let b := boundary true true
    properEven b (node 1) (node 0) = true ∧ adjacent (equality b) (node 0) (node 0) = false ∧
      covers b (node 0) (node 1) = true ∧ rep b (node 0) = rep b (node 1) := by decide +kernel

theorem changed_support_refuses :
    let a := boundary true false
    let b := boundary false false
    a.1 = b.1 ∧ Erase.sameOpen a.1 (node 0) (node 1) = false ∧
      covers b (node 0) (node 1) = false ∧ rep b (node 0) ≠ rep b (node 1) := by decide +kernel

theorem raw_descent :
    (execute (fixture true false)).1.length < (fixture true false).1.length ∧
      (execute (fixture true true)).1.length < (fixture true true).1.length := by decide +kernel

private theorem split_original {f : Nat → Hue} (fit : Proper (fixture false false) f) :
    Proper (SignedTwin.Controls.exampleGraph false) f := by
  let old := SignedTwin.Controls.exampleGraph false
  let new := fixture false false
  have names : old.1 = new.1 := by decide +kernel
  have subset : old.2.all (fun e => new.2.contains e) = true := by decide +kernel
  have keeps : old.2 ⊆ new.2 := fun e used => List.contains_iff_mem.mp (List.all_eq_true.mp subset e used)
  intro u hu v hv edge
  exact fit u (names ▸ hu) v (names ▸ hv) (adjacent_iff.mpr ((adjacent_iff.mp edge).imp (keeps ·) (keeps ·)))

theorem split_forces_distinct (f : Nat → Hue) (fit : Proper (fixture false false) f) :
    f (node 0) ≠ f (node 1) := SignedTwin.Controls.split_forces_distinct f (split_original fit)

private def shade (x : Nat) : Hue :=
  if x = node 2 then 0 else if x = node 1 ∨ x = node 4 then 2 else 1

theorem split_colourable : Colourable (fixture false false) 3 := by
  let p := inspect (fixture false false,0)
  have live : 0 ∈ (fixture false false).1 := List.mem_cons_self
  have width : shape p = true := by decide +kernel
  have odd : (erase p).2.all (fun e => shade e.1 != shade e.2) = true := by decide +kernel
  have even : (table p).all (fun e => (shade e.1 == shade e.2) || (0 == shade e.1) || (0 == shade e.2)) = true := by decide +kernel
  have proper : Proper (erase p) shade := by
    intro u _ v _ edge
    rcases adjacent_iff.mp edge with forward | back
    · exact bne_iff_ne.mp (List.all_eq_true.mp odd (u,v) forward)
    · exact (bne_iff_ne.mp (List.all_eq_true.mp odd (v,u) back)).symm
  have works : ∀ e ∈ table p, allows shade e 0 := by
    intro e used
    simpa only [allows,Bool.or_eq_true_iff,beq_iff_eq,or_assoc] using List.all_eq_true.mp even e used
  obtain ⟨f,fit,_⟩ := (models_exact live width shade).mpr ⟨proper,0,works⟩
  exact ⟨f,fit⟩

theorem odd_only_would_fail :
    ¬ Colourable (PairQuotient.identify (PairQuotient.normalize (fixture false false)) (node 0,node 1)) 3 := by
  let g := fixture false false
  have used : node 0 ∈ (PairQuotient.normalize g).1 := by decide +kernel
  have distinct : node 0 ≠ node 1 := by decide
  rintro yes
  obtain ⟨f,fit,same⟩ := (PairQuotient.identify_exact (PairQuotient.normalize_scoped g) used distinct 3).mp yes
  have proper : Proper g f := fun a ha b hb edge =>
    fit a ha b hb ((PairQuotient.normalize_adjacent ha hb).trans edge)
  exact split_forces_distinct f proper same

theorem safe_answer : answerGraph (fixture true true) = some true := by decide +kernel

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedDominance.Controls
