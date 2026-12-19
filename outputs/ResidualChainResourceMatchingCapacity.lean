import ResidualSemanticSupportChoiceMatchingCapacityNative
import ResidualChainResourceLiftingNative
import ResidualCompanionSquareRecoveryNative
import ResidualChainResourceMatchingObstruction

namespace CanonicalResidual.ChainMatching.Resources.CapacityMatching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth
open SemanticSupport.ChoiceMatching (at_zip read_zip)
open SemanticSupport.ChoiceMatching.Relations.Capacity (Selects WedgeClosed)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput
  (widthCheck widthCheck_exact widthCheck_poly)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning (Correct)

set_option maxHeartbeats 1250000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev Capacity := SemanticSupport.ChoiceMatching.Relations.Capacity.run
private abbrev C := encCNF
private abbrev B := encBool
private abbrev V := encPair encUnary BatchBinary.encLit
private abbrev Ds := encList (encList encNat)
private abbrev O := encOption B

private theorem selects_model (f : CNF Nat) (ds : Demands) :
    Selects (collisionCompatibility f) (positiveRows ds) ↔ ChoicePair.Model
      ((positiveRows ds).zipIdx,ChoicePair.initialRelation (collisionTable f)
        (ChoicePair.options (positiveRows ds).zipIdx)) := by
  let rows := positiveRows ds
  let pool := ChoicePair.options rows.zipIdx
  constructor
  · rintro ⟨pick,live,ok⟩
    refine ⟨pick,?_,?_⟩
    · intro r hr
      obtain ⟨i,h⟩ := read_zip hr
      exact h ▸ live ⟨r.2,i⟩
    · intro r hr s hs apart
      obtain ⟨i,eqI⟩ := read_zip hr
      obtain ⟨j,eqJ⟩ := read_zip hs
      have diff : (⟨r.2,i⟩ : Fin rows.length) ≠ ⟨s.2,j⟩ := fun e => apart (congrArg Fin.val e)
      exact (ChoicePair.allowed_initialized (collisionTable f) pool _ _).mpr
        ⟨ChoicePair.offer_mem hr (eqI ▸ live ⟨r.2,i⟩),
          ChoicePair.offer_mem hs (eqJ ▸ live ⟨s.2,j⟩),ok _ _ diff⟩
  · rintro ⟨pick,live,ok⟩
    refine ⟨pick,fun i => live _ (at_zip rows i),?_⟩
    intro i j diff
    have rel := ok _ (at_zip rows i) _ (at_zip rows j) (fun e => diff (Fin.ext e))
    exact ((ChoicePair.allowed_initialized (collisionTable f) pool _ _).mp rel).2.2

def attempt (f : CNF Nat) (ds : Demands) : Option Bool :=
  let tab := collisionTable f
  Capacity (fun a b => ChoicePath.compatible tab a.2 b.2) (positiveRows ds)

theorem attempt_exact {f : CNF Nat} {ds : Demands} {b : Bool} (hit : attempt f ds = some b) :
    b = true ↔ (project f ds).Satisfiable :=
  ((SemanticSupport.ChoiceMatching.Relations.Capacity.run_exact (collisionCompatibility_symm f) hit).trans
    (selects_model f ds)).trans (project_exact f ds).symm

theorem attempt_returns_iff (f : CNF Nat) (ds : Demands) :
    (attempt f ds).isSome = true ↔ WedgeClosed (collisionCompatibility f) (offerPool ds) :=
  SemanticSupport.ChoiceMatching.Relations.Capacity.run_returns_iff (collisionCompatibility_symm f)

theorem attempt_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => attempt p.1 p.2)
    (encPair C Ds) O := by
  have read : SemanticSupport.ChoiceMatching.Relations.Readable C (fun tab a b =>
      ChoicePath.compatible tab a.2 b.2) := by
    let left := fst (encPair C V) V
    let right := snd (encPair C V) V
    exact ChoicePath.compatible_poly.comp (left.fst'.prod (left.snd'.snd'.prod right.snd'))
  exact (SemanticSupport.ChoiceMatching.Relations.Capacity.run_poly read).comp
    ((collisionTable_poly.comp (fst C Ds)).prod (positiveRows_poly.comp (snd C Ds)))

def inspect (f : CNF Nat) : Option Bool :=
  if Lifting.checked f then attempt f (demands f) else none

theorem inspect_exact {f : CNF Nat} {b : Bool} (hit : inspect f = some b) : b = true ↔ f.Satisfiable := by
  by_cases check : Lifting.checked f = true
  · exact (attempt_exact (by simpa [inspect,check] using hit)).trans (Lifting.checked_sat check)
  · simp [inspect,check] at hit

theorem inspect_poly : ComputableInPolyTime inspect C O :=
  Lifting.checked_poly.ite (attempt_poly.comp (id'.prod demands_poly)) (const none)

/-- Capacity two addresses only alternating failures. The opposite-ticket
hardness encoding has exactly the same decided domain as before. -/
theorem opposite_ticket_domain (f : CNF Nat) :
    (inspect (Lifting.Hardness.encode f)).isSome = true ↔ Lifting.Hardness.AtMostOneOppositeRow f := by
  rw [inspect,if_pos (Lifting.Hardness.checked_encode f),attempt_returns_iff]
  exact ⟨fun two => (Lifting.Hardness.opposite_rows_iff_local f).mp
      ⟨two,Lifting.Hardness.alternating_closes f⟩,
    fun h => ((Lifting.Hardness.opposite_rows_iff_local f).mpr h).two⟩

/-- Use capacity matching after the verified square recovery. If the shape
check fails, keep the existing portfolio. -/
def solve (f : CNF Nat) : Option Bool :=
  if widthCheck f then
    (inspect (CompanionSquare.collapseForMatching f)).orElse (fun _ => CompanionSquare.solve f)
  else CompanionSquare.solve f

theorem solve_exact : Correct solve := by
  intro f b hit
  by_cases width : widthCheck f = true
  · cases h : inspect (CompanionSquare.collapseForMatching f) with
    | none => exact CompanionSquare.solve_exact f b (by simpa [solve,width,h] using hit)
    | some k =>
      have same : k = b := by simpa [solve,width,h] using hit
      subst k
      have well := (widthCheck_exact _).mp width
      exact ((inspect_exact h).trans (CompanionSquare.collapseForMatching_sat f)).trans
        ⟨fun sat => ⟨well,sat⟩,And.right⟩
  · exact CompanionSquare.solve_exact f b (by simpa [solve,width] using hit)

theorem solve_poly : ComputableInPolyTime solve C O :=
  widthCheck_poly.ite
    (BinaryTorsoPath.Mixed.orElse_poly (inspect_poly.comp CompanionSquare.collapseForMatching_poly)
      CompanionSquare.solve_poly) CompanionSquare.solve_poly

end CanonicalResidual.ChainMatching.Resources.CapacityMatching
