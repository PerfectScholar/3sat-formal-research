import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentProjection
import ResidualAffineBoundarySyndromeGuardPathChoicePairProjectionNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domains)
open PairCompatibility (Board Vertex Endpoint allowed allowed_poly prepare_poly inspect_poly)
open ChoicePairProjection (Task Frame Joint supports supports_poly family_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1650000
set_option maxRecDepth 4900

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encList R
private abbrev Ds := encList D
private abbrev V := encPair N D
private abbrev Vs := encList V
private abbrev E := encPair N R
private abbrev Es := encList E
private abbrev Ms := encList Es
private abbrev P := encPair E E
private abbrev Ps := encList P
private abbrev S := encPair Vs Ps
private abbrev OS := encOption S
private abbrev J := encPair R R
private abbrev Js := encList J
private abbrev W := encPair S (encPair V V)
private abbrev F := encPair Vs (encPair Js Vs)
private abbrev WF := encPair W F
private abbrev O := encOracle
private abbrev Answer := encOption B
private abbrev Work := encPair S (encPair Ms Es)

attribute [local irreducible] ComputableInPolyTime encPair encList allowed in
theorem coexist_poly :
    ComputableInPolyTime (fun p : Board × Endpoint × Endpoint => coexist p.1 p.2.1 p.2.2) (encPair S P) B := by
  let edge := snd S P
  let distinct := bool_not.comp (beq edge.fst'.fst' edge.snd'.fst')
  let same := beq edge.fst'.snd' edge.snd'.snd'
  exact bool_and' (bool_or' distinct same) allowed_poly

private abbrev Scan := encPair S (encPair Es Es)
private abbrev Trim := encPair (encPair S E) Es

attribute [local irreducible] ComputableInPolyTime encPair encList coexist in
theorem blockers_poly :
    ComputableInPolyTime (fun p : Board × Mask × List Endpoint => blockers p.1 p.2.1 p.2.2)
      Scan Es := by
  let p := fst Scan E
  let e := snd Scan E
  let test := bool_and' (bool_not.comp (contains p.snd'.fst' e)) (coexist_poly.comp (p.fst'.prod (e.prod e)))
  exact filterWithInput (test := fun (p : Board × Mask × List Endpoint) e => !p.2.1.contains e && coexist p.1 e e)
    (snd S (encPair Es Es)).snd' test

theorem retained_poly :
    ComputableInPolyTime (fun p : Endpoint × List Mask => retained p.1 p.2) (encPair E Ms) Ms := by
  let root := fst (encPair E Ms) Es
  exact filterWithInput (test := fun (p : Endpoint × List Mask) m => m.contains p.1)
    (snd E Ms) (contains (snd (encPair E Ms) Es) root.fst')

attribute [local irreducible] ComputableInPolyTime encPair encList coexist in
theorem compatiblePool_poly :
    ComputableInPolyTime (fun p : (Board × Endpoint) × List Endpoint => compatiblePool p.1.1 p.1.2 p.2) Trim Es := by
  let info := (fst Trim E).fst'
  let query := info.fst'.prod (info.snd'.prod (snd Trim E))
  exact filterWithInput (test := fun (p : (Board × Endpoint) × List Endpoint) e => coexist p.1.1 p.1.2 e)
    (snd (encPair S E) Es) (coexist_poly.comp query)

attribute [local irreducible] ComputableInPolyTime encPair encList blockers retained compatiblePool in
theorem hunt_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Board × List Mask × List Endpoint => hunt p.1 cap p.2.1 p.2.2) Work B := by
  let view := snd S (encPair Ms Es)
  let nil := (listIsEmpty' Es).comp view.fst'
  induction cap with
  | zero => exact nil
  | succ n ih =>
    let ctx := fst Work E
    let e := snd Work E
    let reduced := retained_poly.comp (e.prod ctx.snd'.fst')
    let possible := compatiblePool_poly.comp ((ctx.fst'.prod e).prod ctx.snd'.snd')
    let proceed := ih.comp (ctx.fst'.prod (reduced.prod possible))
    let first := (headD (encA := Es) (encL := Ms) []).comp view.fst'
    let choices := blockers_poly.comp ((fst S (encPair Ms Es)).prod (first.prod view.snd'))
    let search := anyWithInput (test := fun (p : Board × List Mask × List Endpoint) e =>
      hunt p.1 n (retained e p.2.1) (compatiblePool p.1 e p.2.2)) choices proceed
    apply (nil.ite (const true) search).of_enc_eq
    rintro ⟨s,rows,pool⟩
    cases rows <;> rfl

theorem certified_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Board × List Mask × List Endpoint => certified cap p.1 p.2.1 p.2.2) Work B := by
  let count := (length_list Es).comp (snd S (encPair Ms Es)).fst'
  exact bool_and' (unary_le' count (const cap)) (bool_not.comp (hunt_poly cap))

private abbrev Mark := encPair W (encPair Es J)
private abbrev Many := encPair W (encPair Es Js)

attribute [local irreducible] ComputableInPolyTime encPair encList supports in
theorem mask_poly :
    ComputableInPolyTime (fun p : Task × List Endpoint × Joint => mask p.1 p.2.1 p.2.2) Mark Es := by
  let ctx := fst Mark E
  let query := ctx.fst'.prod (ctx.snd'.snd'.prod (snd Mark E))
  exact filterWithInput (test := fun (p : Task × List Endpoint × Joint) e => supports p.1 p.2.2 e)
    (snd W (encPair Es J)).fst' (supports_poly.comp query)

attribute [local irreducible] ComputableInPolyTime encPair encList mask in
theorem masks_poly :
    ComputableInPolyTime (fun p : Task × List Endpoint × List Joint => masks p.1 p.2.1 p.2.2) Many Ms := by
  let ctx := fst Many J
  let items := mapWithInput (f := fun (p : Task × List Endpoint × List Joint) j => mask p.1 p.2.1 j)
    (snd W (encPair Es Js)).snd' (mask_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (snd Many J))))
  exact (AutarkyProfile.dedup_poly Es).comp items

private abbrev Job := encPair WF S

theorem useFour_poly (cap : Nat) : ComputableInPolyTime (useFour cap) W B := by
  let duo := snd S (encPair V V)
  let left := unary_le' ((length_list R).comp duo.fst'.snd') (const 3)
  let right := unary_le' ((length_list R).comp duo.snd'.snd') (const 3)
  apply (bool_and' (const (encIn := W) (decide (4 ≤ cap))) (bool_and' left right)).of_enc_eq
  intro t
  change B (decide (4 ≤ cap ∧ t.2.1.2.length ≤ 3 ∧ t.2.2.2.length ≤ 3)) =
    B (decide (4 ≤ cap) && (decide (t.2.1.2.length ≤ 3) && decide (t.2.2.2.length ≤ 3)))
  rfl

attribute [local irreducible] ComputableInPolyTime encPair encList masks ChoicePairProjection.family in
theorem checked_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Task × Frame) × Board => checked cap p.1.1 p.1.2 p.2) Job B := by
  let front := fst WF S
  let list := family_poly.comp (front.fst'.fst'.prod front.snd'.snd'.snd')
  let src := fst Job Es
  let pool := snd Job Es
  let masks := masks_poly.comp (src.fst'.fst'.prod (pool.prod src.fst'.snd'.snd'.fst'))
  let args := src.snd'.prod (masks.prod pool)
  let first := (bool_not.comp (hunt_poly 4)).comp args
  let second := (certified_poly cap).comp args
  let shallow := (useFour_poly cap).comp src.fst'.fst'
  exact (shallow.ite first second).comp ((id' (encIn := Job)).prod list)

attribute [local irreducible] ComputableInPolyTime encPair encList checked ChoicePairProjection.read ChoicePairProjection.project in
theorem gate_poly (cap : Nat) : ComputableInPolyTime (gate cap) W OS := by
  let pair := snd S (encPair V V)
  let same := beq pair.fst'.fst' pair.snd'.fst'
  let job := ((id' (encIn := WF)).prod ChoicePairProjection.project_poly).comp
    ((id' (encIn := W)).prod ChoicePairProjection.read_poly)
  let accepted := (checked_poly cap).ite ((optionSome S).comp (snd WF S)) (const none)
  exact (same.ite (const none) (accepted.comp job)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList gate in
theorem scan_poly (cap : Nat) : ComputableInPolyTime (scan cap) S OS := by
  let p := fst (encPair S V) V
  let query := p.fst'.prod (p.snd'.prod (snd (encPair S V) V))
  have scanOne : ComputableInPolyTime (fun p : Board × Vertex => p.1.1.findSome? (fun b => gate cap (p.1,(p.2,b))))
      (encPair S V) OS := findSome_poly (fst S V).fst' ((gate_poly cap).comp query)
  exact findSome_poly (fst Vs Ps) scanOne

theorem step_poly (cap : Nat) : ComputableInPolyTime (step cap) S OS := by
  let next := optionElimWithInput (body := fun (_ : Board) out => some out) ChoicePairProjection.step_poly
    (scan_poly cap) ((optionSome S).comp (snd S S))
  apply next.of_enc_eq
  intro s
  change OS (step cap s) = OS ((ChoicePairProjection.step s).elim (scan cap s) some)
  cases h : ChoicePairProjection.step s <;> simp [step,h]

theorem close_poly (cap : Nat) : ComputableInPolyTime (close cap) S S :=
  PairCompatibility.closeWith_poly (step_poly cap) step_sublist

theorem from_board_poly (cap : Nat) : ComputableInPolyTime (fromBoard cap) S Answer :=
  inspect_poly.comp (close_poly cap)

attribute [local irreducible] ComputableInPolyTime encPair encList checkPins fromBoard PairCompatibility.prepare in
theorem decide_domains_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Oracle × Domains => decideDomains cap p.1 p.2) (encPair O Ds) Answer := by
  let live := ReportElimination.check_poly.comp ((fst O Ds).prod (const []))
  exact (live.ite ((from_board_poly cap).comp prepare_poly) (const (some false))).of_enc_eq (fun _ => rfl)

def attempt (f : CNF Nat) : Option Bool :=
  let o := build (OneMiddle.binaryPart f)
  decideDomains 9 o (ChoiceFusion.singletonMenus (ChoiceDominance.close o (OneMiddle.widePart f)))

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  have bin := OneMiddle.binaryPart_width f
  exact ((decide_domains_exact hit).trans (ChoiceFusion.singletonMenus_exact bin)).trans
    ((ChoiceDominance.close_exact bin).trans (exists_congr (OneMiddle.partition_exact f)))

attribute [local irreducible] ComputableInPolyTime encList encPair decideDomains ChoiceDominance.close ChoiceFusion.singletonMenus in
theorem attempt_poly : ComputableInPolyTime attempt C Answer := by
  have narrow : ComputableInPolyTime OneMiddle.narrow R B :=
    (unary_le' (length_list L) (const 2)).of_enc_eq (fun _ => by simp only [OneMiddle.narrow])
  have core : ComputableInPolyTime OneMiddle.binaryPart C C := filter narrow
  have wide : ComputableInPolyTime OneMiddle.widePart C C := filter (bool_not.comp narrow)
  have setup : ComputableInPolyTime (fun f => (build (OneMiddle.binaryPart f),OneMiddle.widePart f)) C (encPair O C) :=
    (build_poly.comp core).prod wide
  have payload : ComputableInPolyTime
      (fun p : Oracle × CNF Nat => ChoiceFusion.singletonMenus (ChoiceDominance.close p.1 p.2))
      (encPair O C) Ds := ChoiceFusion.singletonMenus_poly.comp ChoiceDominance.close_poly
  have closeOut : ComputableInPolyTime
      (fun p : Oracle × CNF Nat => decideDomains 9 p.1 (ChoiceFusion.singletonMenus (ChoiceDominance.close p.1 p.2)))
      (encPair O C) Answer := (decide_domains_poly 9).comp ((fst O C).prod payload)
  exact closeOut.comp setup

def solveCNF (width localCap cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt f).orElse fun _ => ChoicePairProjection.solveCNF width localCap cap fallback f

theorem solveCNF_exact {width localCap cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF width localCap cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt f with
  | none => exact ChoicePairProjection.solveCNF_exact (by simpa [solveCNF,h] using hit)
  | some a =>
    have eq : a = b := by simpa [solveCNF,h] using hit
    exact eq ▸ attempt_exact h

attribute [local irreducible] attempt ChoicePairProjection.solveCNF in
theorem solveCNF_poly (width localCap cap fallback : Nat) :
    ComputableInPolyTime (solveCNF width localCap cap fallback) C Answer :=
  orElse_poly attempt_poly (ChoicePairProjection.solveCNF_poly width localCap cap fallback)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent
