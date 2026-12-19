import ResidualBinaryTorsoPathCycleNative
import ResidualBinaryTorsoPathCycleCoverage

/-! Use one-cut closure on the actual residual and independently on each component. -/
namespace CanonicalResidual.BinaryTorsoPath.Cycle.MixedCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open Components (pieces pieces_poly)

set_option maxHeartbeats 1800000

def pieceAnswer (f : CNF Nat) : Option Bool :=
  (Mixed.pieceAnswer f).orElse (fun _ => Cycle.attempt f)

def replies (f : CNF Nat) : List (Option Bool) := (pieces f).map (fun p => pieceAnswer p.2)

def later (f : CNF Nat) : Option Bool :=
  (Cycle.attempt f).orElse (fun _ => meet (replies f))

def solve (f : CNF Nat) : Option Bool :=
  (Mixed.solve f).orElse (fun _ => later f)

def LocalCover (f : CNF Nat) : Prop := Mixed.LocalCover f ∨ HasCut f

def Coverage (f : CNF Nat) : Prop := LocalCover f ∨ ∀ p ∈ pieces f,LocalCover p.2

theorem piece_answer_exact {f : CNF Nat} {b : Bool} (out : pieceAnswer f = some b) :
    b = true ↔ f.Satisfiable :=
  Mixed.orElse_sound (fun _ => Mixed.piece_answer_exact) (fun _ => Cycle.attempt_exact) out

theorem solve_exact {f : CNF Nat} {b : Bool} (out : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : Mixed.solve f with
  | some c =>
    have eq : c = b := by simpa only [solve,old,Option.orElse_some,Option.some.injEq] using out
    exact eq ▸ Mixed.solve_exact old
  | none =>
    have noEmpty : [] ∉ f := by
      intro has
      rw [Mixed.solve,PairSearch.ComponentSearch.solve,ite_eq_left (List.contains_iff_mem.mpr has)] at old
      contradiction
    have adjusted : later f = some b := by simpa only [solve,old,Option.orElse_none] using out
    exact Mixed.orElse_sound (fun _ => Cycle.attempt_exact)
      (fun _ => Mixed.meet_exact_for pieceAnswer piece_answer_exact noEmpty) adjusted

theorem solve_retains {f : CNF Nat} {b : Bool} (out : Mixed.solve f = some b) :
    solve f = some b := by
  simp only [solve,out,Option.orElse_some]

theorem solve_total {f : CNF Nat} (width : WidthThree f) (cover : Coverage f) :
    ∃ b,solve f = some b := by
  rcases cover with (old | closed) | component
  · obtain ⟨b,h⟩ := Mixed.solve_total width (.inl old)
    exact ⟨b,solve_retains h⟩
  · obtain ⟨b,h,_⟩ := Cycle.attempt_complete closed
    have hit : later f = some b := by simp only [later,h,Option.orElse_some]
    exact Mixed.orElse_later ⟨b,hit⟩
  · have total : ∀ p ∈ pieces f, ∃ b,pieceAnswer p.2 = some b := by
      intro p used
      rcases component p used with old | closed
      · have localWidth : WidthThree p.2 := by
          obtain ⟨names,_,rfl⟩ := List.mem_map.mp used
          exact fun r hr => width r (TwoTerminal.mem_local.mp hr).1
        obtain ⟨b,h⟩ := Mixed.piece_total localWidth old
        exact ⟨b,by simp only [pieceAnswer,h,Option.orElse_some]⟩
      · obtain ⟨b,h,_⟩ := Cycle.attempt_complete closed
        exact Mixed.orElse_later ⟨b,h⟩
    have decided : ∃ b,later f = some b := Mixed.orElse_later (Mixed.meet_total_for pieceAnswer total)
    exact Mixed.orElse_later decided

private abbrev C := encCNF
private abbrev O := encOption encBool

theorem piece_answer_poly : ComputableInPolyTime pieceAnswer C O :=
  Mixed.orElse_poly Mixed.piece_answer_poly Cycle.attempt_poly

theorem replies_poly : ComputableInPolyTime replies C (encList O) :=
  (map (piece_answer_poly.comp (snd (encList encNat) C))).comp pieces_poly

theorem solve_poly : ComputableInPolyTime solve C O :=
  Mixed.orElse_poly Mixed.solve_poly (Mixed.orElse_poly Cycle.attempt_poly (Mixed.meet_poly.comp replies_poly))

theorem solve_namedRing {n : Nat} (large : 2 ≤ n) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    solve (namedRing n ρ) = some true := by
  have new := namedRing_accepted large inj
  cases h : Mixed.solve (namedRing n ρ) with
  | none => simp only [solve,h,Option.orElse_none,later,new,Option.orElse_some]
  | some b =>
    have eq := (Mixed.solve_exact h).mpr ((Cycle.attempt_exact new).mp rfl)
    exact eq ▸ solve_retains h

open PairSearch (path)
private def ringPlusPath : CNF Nat :=
  (naeRing 5).reverse ++ (path 6).relabel (· + 100)

#eval (Mixed.solve ringPlusPath,Cycle.attempt ringPlusPath,solve ringPlusPath)

end CanonicalResidual.BinaryTorsoPath.Cycle.MixedCover

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)

local notation "loopSolve" => BinaryTorsoPath.Cycle.MixedCover.solve

def withCycleSearch (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => loopSolve (directHardResidual g f))

theorem cycle_search_exact {g : Gadget} {f : CNF Nat} {b : Bool} (out : withCycleSearch g f = some b) :
    b = true ↔ f ∈ EUThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => hard_covering_result_exact)
    (fun _ hit => (BinaryTorsoPath.Cycle.MixedCover.solve_exact hit).trans (hard_table_exact g f)) out

theorem cycle_search_retains {g : Gadget} {f : CNF Nat} {b : Bool} (old : withPathSearch g f = some b) :
    withCycleSearch g f = some b := by
  cases h : hardCoveringResult g f with
  | some c => simpa only [withCycleSearch,withPathSearch,h,Option.orElse_some] using old
  | none =>
    have hit := BinaryTorsoPath.Cycle.MixedCover.solve_retains
      (by simpa only [withPathSearch,h,Option.orElse_none] using old)
    simpa only [withCycleSearch,h,Option.orElse_none] using hit

attribute [local irreducible] hardCoveringResult directHardResidual BinaryTorsoPath.Cycle.MixedCover.solve
  ComputableInPolyTime encList encPair in
theorem cycle_search_poly (g : Gadget) :
    ComputableInPolyTime (withCycleSearch g) encCNF (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly (hard_covering_result_poly g)
    (ComputableInPolyTime.comp BinaryTorsoPath.Cycle.MixedCover.solve_poly (hard_table_poly g))

theorem P_eq_NP_of_covered_cycles_paths_and_pairs (g : Gadget)
    (cover : ∀ f,hardCoveringResult g f = none →
      BinaryTorsoPath.Cycle.MixedCover.Coverage (directHardResidual g f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let ask (r : CNF Nat) : Bool := (loopSolve r).getD false
  have cost : ComputableInPolyTime ask encCNF encBool :=
    optionGetDWithInput BinaryTorsoPath.Cycle.MixedCover.solve_poly (const false)
  apply P_eq_NP_of_unresolved_table_solver g ask cost _ enc
  intro f prior
  obtain ⟨b,hit⟩ := BinaryTorsoPath.Cycle.MixedCover.solve_total (actual_direct_width g f) (cover f prior)
  simpa only [ask,hit,Option.getD_some] using BinaryTorsoPath.Cycle.MixedCover.solve_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
