import ResidualAffineBoundarySyndromeGuardPathChoiceComponentsSolver
import ResidualAffineBoundarySyndromeGuardPathChoiceComponentsNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Satisfiable)
open OneMiddle (binaryPart widePart)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire valid decoded valid_poly decoded_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1100000
set_option maxRecDepth 4500

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Cs := encList C
private abbrev G := encSystem
private abbrev W := encPair (encOption L) E
private abbrev Ws := encList W
private abbrev O := encOracle
private abbrev Reply := encOption B
private abbrev Replies := encList Reply
private abbrev StateCode := encPair G C
private abbrev Region := encPair C Ws
private abbrev Reduced := encPair G Region
private abbrev Union := encPair O Region

private theorem narrow_poly : ComputableInPolyTime OneMiddle.narrow R B :=
  (unary_le' (length_list L) (const 2)).of_enc_eq (fun _ => by simp only [OneMiddle.narrow])

private theorem binaryPart_poly : ComputableInPolyTime binaryPart C C := filter narrow_poly

private theorem widePart_poly : ComputableInPolyTime widePart C C := filter (bool_not.comp narrow_poly)

theorem combine_poly : ComputableInPolyTime combine Replies Reply := by
  let positive := contains (id' (encIn := Replies)) (const (some true))
  let undecided := contains (id' (encIn := Replies)) (const (none : Option Bool))
  exact positive.ite (const (some true)) (undecided.ite (const none) (const (some false)))

attribute [local irreducible] Factors.factor run combine in
theorem solveUnion_poly (localCap cap : Nat) :
    ComputableInPolyTime (fun p : Oracle × CNF Nat × List Wire => solveUnion localCap cap p.1 p.2.1 p.2.2)
      Union Reply := by
  let job := encPair Union Cs
  let f := fst job C
  let item := (run_poly cap).comp (f.fst'.fst'.prod (listAppend' f.fst'.snd'.fst' (snd job C)))
  have replies : ComputableInPolyTime
      (fun p : (Oracle × CNF Nat × List Wire) × Factors.Cuts =>
        p.2.map (fun g => run cap p.1.1 (p.1.2.1 ++ g))) job Replies :=
    mapWithInput (f := fun (p : (Oracle × CNF Nat × List Wire) × Factors.Cuts) (g : CNF Nat) =>
      run cap p.1.1 (p.1.2.1 ++ g)) (snd Union Cs) item
  let cuts := (Factors.factor_poly localCap).comp (snd O Region).snd'
  have completed : ComputableInPolyTime
      (fun p : (Oracle × CNF Nat × List Wire) × Factors.Cuts =>
        combine (p.2.map (fun g => run cap p.1.1 (p.1.2.1 ++ g)))) job Reply :=
    combine_poly.comp replies
  let result := optionElimWithInput (body := fun (p : Oracle × CNF Nat × List Wire) fs =>
    combine (fs.map (fun g => run cap p.1 (p.2.1 ++ g)))) cuts (const none) completed
  apply ((fst O Region).fst'.ite (const (some false)) result).of_enc_eq
  intro p
  let done (fs : Factors.Cuts) := combine (fs.map (fun g => run cap p.1 (p.2.1 ++ g)))
  change Reply (if p.1.1 then some false else (Factors.factor localCap p.2.2).bind done) =
    Reply (if p.1.1 then some false else (Factors.factor localCap p.2.2).elim none done)
  cases Factors.factor localCap p.2.2 <;> rfl

attribute [local irreducible] solveUnion AffineWidthTwo.replace widePart binaryPart in
theorem solveReduced_poly (localCap cap : Nat) :
    ComputableInPolyTime (fun p : Equations × CNF Nat × List Wire => solveReduced localCap cap p.1 p.2.1 p.2.2)
      Reduced Reply := by
  let ctx := fst Reduced G
  let f := ctx.snd'.fst'
  let binary := listAppend' (binaryPart_poly.comp f) (Cofactor.AffineHorn.asCNF_poly.comp (snd Reduced G))
  let plan := (build_poly.comp binary).prod ((widePart_poly.comp f).prod ctx.snd'.snd')
  let keep := (solveUnion_poly localCap cap).comp plan
  let input := AffineWidthTwo.replace_poly.comp (fst G Region)
  let code := optionElimWithInput (body := fun (p : Equations × CNF Nat × List Wire) g =>
    solveUnion localCap cap (build (binaryPart p.2.1 ++ AffineWidthTwo.asCNF g)) (widePart p.2.1) p.2.2)
    input (const none) keep
  apply code.of_enc_eq
  intro p
  let done (g : Equations) := solveUnion localCap cap
    (build (binaryPart p.2.1 ++ AffineWidthTwo.asCNF g)) (widePart p.2.1) p.2.2
  change Reply ((AffineWidthTwo.replace p.1).bind done) = Reply ((AffineWidthTwo.replace p.1).elim none done)
  cases AffineWidthTwo.replace p.1 <;> rfl

theorem solveGraph_poly (localCap cap : Nat) :
    ComputableInPolyTime (fun p : Equations × List Wire => solveGraph localCap cap p.1 p.2) (encPair G Ws) Reply :=
  (solveReduced_poly localCap cap).comp ((fst G Ws).prod (OneMiddle.strip_poly.comp (snd G Ws)))

attribute [local irreducible] solveGraph valid decoded in
theorem solveAt_poly (localCap cap : Nat) :
    ComputableInPolyTime (fun p : State × List Nat => solveAt localCap cap p.1 p.2) (encPair StateCode Ns) Reply := by
  let q := fst StateCode Ns
  let names := listAppend' (snd StateCode Ns) (AffineRows.labels_poly.comp q.fst')
  let input := names.prod q.snd'
  let check := valid_poly.comp input
  let result := (solveGraph_poly localCap cap).comp (q.fst'.prod (decoded_poly.comp input))
  exact (check.ite result (const none)).of_enc_eq (fun _ => rfl)

def attempt (width localCap cap : Nat) (q : State) : Option Bool :=
  (BypassRegions.candidates width q.2).findSome? (solveAt localCap cap q)

theorem attempt_exact {width localCap cap : Nat} {q : State} {b : Bool}
    (found : attempt width localCap cap q = some b) : b = true ↔ Satisfiable q := by
  obtain ⟨ns,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact solveAt_exact hit

theorem attempt_discovers {width localCap cap : Nat} {q : State} {ns : List Nat}
    (listed : ns ∈ BypassRegions.candidates width q.2) (hit : (solveAt localCap cap q ns).isSome = true) :
    (attempt width localCap cap q).isSome = true := by
  cases h : attempt width localCap cap q with
  | some b => rfl
  | none =>
    have miss := List.findSome?_eq_none_iff.mp h ns listed
    simp [miss] at hit

theorem attempt_poly (width localCap cap : Nat) :
    ComputableInPolyTime (attempt width localCap cap) StateCode Reply :=
  findSome_poly ((BypassRegions.candidates_poly width).comp (snd G C)) (solveAt_poly localCap cap)

def solveCNF (width localCap cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width localCap cap ([],f)).orElse fun _ => OneMiddle.solveCNF width localCap cap fallback f

theorem solveCNF_exact {width localCap cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF width localCap cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold solveCNF at found
  cases h : attempt width localCap cap ([],f) with
  | none => exact OneMiddle.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    have sat : Satisfiable ([],f) ↔ f.Satisfiable := by simp [Satisfiable,AffineSystem.Holds,CNF.Satisfiable]
    exact same ▸ ((attempt_exact h).trans sat)

attribute [local irreducible] attempt OneMiddle.solveCNF in
theorem solveCNF_poly (width localCap cap fallback : Nat) :
    ComputableInPolyTime (solveCNF width localCap cap fallback) C Reply :=
  orElse_poly ((attempt_poly width localCap cap).comp ((const []).prod id'))
    (OneMiddle.solveCNF_poly width localCap cap fallback)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
