import ResidualAffineBoundarySyndromeGuardPathOneMiddleSolver

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open BypassRegions (table reads canRemove entering leaving table_poly weak_poly reads_poly canRemove_poly
  insideWires_poly optionList_poly entering_poly leaving_poly pairTable_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire Edge Graph valid decoded valid_poly decoded_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Cs := encList C
private abbrev G := encSystem
private abbrev W := encPair (encOption L) E
private abbrev Ws := encList W
private abbrev Q := encPair Ws Ns
private abbrev O := encOracle
private abbrev Bank := encPair O Ws
private abbrev Frame := encPair O Ns
private abbrev Reply := encOption B
private abbrev StateCode := encPair G C
private abbrev Region := encPair C Ws
private abbrev Reduced := encPair G Region
private abbrev Union := encPair O Region

private theorem tagged_poly : ComputableInPolyTime (fun w : Wire => w.1.isSome) W B :=
  optionIsSome (fst (encOption L) E)

private theorem bare_poly : ComputableInPolyTime (fun w : Wire => w.1.isNone) W B :=
  (bool_not.comp tagged_poly).of_enc_eq (fun w => by cases h : w.1 <;> simp [h,Function.comp_apply])

theorem bareInside_poly : ComputableInPolyTime bareInside Ws Es :=
  (map (snd (encOption L) E)).comp ((filter bare_poly).comp insideWires_poly)

theorem guardedInside_poly : ComputableInPolyTime guardedInside Ws Ws :=
  (filter tagged_poly).comp insideWires_poly

private theorem chainable_poly :
    ComputableInPolyTime (fun p : (Oracle × List Wire) × Wire => chainable p.1.1 p.1.2 p.2)
      (encPair Bank W) B := by
  let q := encPair Bank W
  let ctx := fst q W
  let source := ctx.snd'.snd'.snd'
  let target := (snd q W).snd'.fst'
  have test : ComputableInPolyTime (fun p : ((Oracle × List Wire) × Wire) × Wire =>
      reads p.1.1.1 p.1.2.2.2 p.2.2.1) (encPair q W) B :=
    reads_poly.comp (ctx.fst'.fst'.prod (source.prod target))
  exact anyWithInput (test := fun (p : (Oracle × List Wire) × Wire) z => reads p.1.1 p.2.2.2 z.2.1)
    (fst Bank W).snd' test

attribute [local irreducible] ComputableInPolyTime encPair encList table chainable bareInside guardedInside in
theorem marked_poly : ComputableInPolyTime marked Ws Ns := by
  let ready := (table_poly.comp bareInside_poly).prod guardedInside_poly
  have scan : ComputableInPolyTime
      (fun p : Oracle × List Wire => p.2.filter (chainable p.1 p.2)) Bank Ws :=
    filterWithInput (snd O Ws) chainable_poly
  exact ((map (snd (encOption L) E).fst').comp scan).comp ready

attribute [local irreducible] ComputableInPolyTime encPair encList canRemove table marked Factors.vertices in
theorem ports_poly : ComputableInPolyTime ports Ws Ns := by
  let j := encPair Frame Ns
  let ctx := fst j N
  let scan := canRemove_poly.comp (ctx.fst'.prod (snd j N))
  have choose : ComputableInPolyTime
      (fun p : (Oracle × List Nat) × List Nat => p.2.filter (canRemove p.1.1 p.1.2)) j Ns :=
    filterWithInput (snd Frame Ns) scan
  let ready := ((table_poly.comp weak_poly).prod marked_poly).prod Factors.vertices_poly
  exact choose.comp ready

private theorem allIncidence_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => p.1.filter (inPorts p.2)) Q Ws := by
  let ps := (fst Q W).snd'
  let e := (snd Q W).snd'
  exact filterWithInput (fst Ws Ns) (bool_and' (contains ps e.fst') (contains ps e.snd'))

theorem bareCore_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => bareCore p.1 p.2) Q Es :=
  (map (snd (encOption L) E)).comp ((filter bare_poly).comp allIncidence_poly)

theorem taggedCore_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => taggedCore p.1 p.2) Q Ws :=
  (filter tagged_poly).comp allIncidence_poly

private abbrev Front := encPair Bank W
private abbrev Middle := encPair Front W
private abbrev TwoBanks := encPair Bank Ws
private abbrev Incoming := encPair TwoBanks W
private abbrev Inputs := encPair TwoBanks Ws

private theorem clauseTriple_poly :
    ComputableInPolyTime (fun p : (Wire × Wire) × Wire => clauseTriple p.1.1 p.1.2 p.2)
      (encPair (encPair W W) W) R := by
  let left := fst (encPair W W) W
  let a := optionList_poly.comp left.fst'.fst'
  let b := optionList_poly.comp left.snd'.fst'
  let c := optionList_poly.comp (snd (encPair W W) W).fst'
  exact listAppend' (listAppend' a b) c

attribute [local irreducible] reads clauseTriple in
private theorem afterMiddle_poly :
    ComputableInPolyTime (fun p : ((Oracle × List Wire) × Wire) × Wire =>
      afterMiddle p.1.1.1 p.1.1.2 p.1.2 p.2) Middle C := by
  let ctx := fst Middle W
  let w := ctx.fst'.snd'
  let m := ctx.snd'
  let z := snd Middle W
  have query : ComputableInPolyTime (fun p : (((Oracle × List Wire) × Wire) × Wire) × Wire =>
      reads p.1.1.1.1 p.1.2.2.2 p.2.2.1) (encPair Middle W) B :=
    reads_poly.comp (ctx.fst'.fst'.fst'.prod (m.snd'.snd'.prod z.snd'.fst'))
  let hit := filterWithInput (test := fun (p : ((Oracle × List Wire) × Wire) × Wire) z =>
    reads p.1.1.1 p.2.2.2 z.2.1) (fst Front W).fst'.snd' query
  exact mapWithInput (f := fun (p : ((Oracle × List Wire) × Wire) × Wire) z => clauseTriple p.1.2 p.2 z)
    hit (clauseTriple_poly.comp ((w.prod m).prod z))

attribute [local irreducible] reads afterMiddle in
private theorem withMiddle_poly :
    ComputableInPolyTime (fun p : ((Oracle × List Wire) × List Wire) × Wire =>
      withMiddle p.1.1.1 p.1.2 p.1.1.2 p.2) Incoming C := by
  let ctx := fst Incoming W
  let w := ctx.snd'
  let m := snd Incoming W
  let bank := ctx.fst'.fst'
  have test : ComputableInPolyTime (fun p : (((Oracle × List Wire) × List Wire) × Wire) × Wire =>
      reads p.1.1.1.1 p.1.2.2.2 p.2.2.1) (encPair Incoming W) B :=
    reads_poly.comp (bank.fst'.prod (w.snd'.snd'.prod m.snd'.fst'))
  let passed := filterWithInput (test := fun (p : ((Oracle × List Wire) × List Wire) × Wire) m =>
    reads p.1.1.1 p.2.2.2 m.2.1) (fst TwoBanks W).snd' test
  exact flatMapWithInput (f := fun (p : ((Oracle × List Wire) × List Wire) × Wire) m =>
    afterMiddle p.1.1.1 p.1.1.2 p.2 m) passed (afterMiddle_poly.comp ((bank.prod w).prod m))

attribute [local irreducible] ComputableInPolyTime encPair encList withMiddle BypassRegions.pairTable in
private theorem chargeTable_poly :
    ComputableInPolyTime (fun p : ((Oracle × List Wire) × List Wire) × List Wire =>
      chargeTable p.1.1.1 p.2 p.1.2 p.1.1.2) Inputs C := by
  let sources := snd TwoBanks Ws
  let bank := (fst TwoBanks Ws).fst'
  let pair := pairTable_poly.comp (bank.prod sources)
  let item := flatMapWithInput (f := fun (p : ((Oracle × List Wire) × List Wire) × List Wire) w =>
    withMiddle p.1.1.1 p.1.2 p.1.1.2 w) sources
    (withMiddle_poly.comp (((fst Inputs W).fst').prod (snd Inputs W)))
  exact (AutarkyProfile.dedup_poly R).comp (listAppend' pair item)

attribute [local irreducible] ComputableInPolyTime encPair encList table bareCore entering leaving taggedCore chargeTable in
theorem charges_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => charges p.1 p.2) Q C := by
  let core := table_poly.comp bareCore_poly
  have prepare : ComputableInPolyTime (fun p : List Wire × List Nat =>
      (((table (bareCore p.1 p.2),leaving p.1 p.2),taggedCore p.1 p.2),entering p.1 p.2)) Q Inputs :=
    ((core.prod leaving_poly).prod taggedCore_poly).prod entering_poly
  exact chargeTable_poly.comp prepare

attribute [local irreducible] ComputableInPolyTime encPair encList charges BypassPairs.retained ports in
theorem strip_poly : ComputableInPolyTime strip Ws Region := by
  have pair : ComputableInPolyTime
      (fun p : List Wire × List Nat => (charges p.1 p.2,BypassPairs.retained p.1 p.2)) Q Region :=
    charges_poly.prod BypassPairs.retained_poly
  exact pair.comp ((id' (encIn := Ws)).prod ports_poly)

private theorem narrow_poly : ComputableInPolyTime narrow R B :=
  (unary_le' (length_list L) (const 2)).of_enc_eq (fun _ => by simp only [narrow])

private theorem binaryPart_poly : ComputableInPolyTime binaryPart C C := filter narrow_poly

private theorem widePart_poly : ComputableInPolyTime widePart C C := filter (bool_not.comp narrow_poly)

private theorem augment_poly :
    ComputableInPolyTime (fun p : CNF Nat × Factors.Cuts => augment p.1 p.2) (encPair C Cs) Cs := by
  let input := encPair C Cs
  exact mapWithInput (f := fun (p : CNF Nat × Factors.Cuts) r => p.1 ++ r) (snd C Cs)
    (listAppend' (fst input C).fst' (snd input C))

attribute [local irreducible] Factors.factor BypassPairs.solveCutList augment in
theorem solveUnion_poly (localCap wideCap : Nat) :
    ComputableInPolyTime (fun p : Oracle × CNF Nat × List Wire => solveUnion localCap wideCap p.1 p.2.1 p.2.2)
      Union Reply := by
  let ctx := fst Union Cs
  let oracle := fst O Region
  let result := (Factors.factor_poly localCap).comp (snd O Region).snd'
  let more := augment_poly.comp (ctx.snd'.fst'.prod (snd Union Cs))
  let completed := (BypassPairs.solveCutList_poly (wideCap+localCap)).comp (ctx.fst'.prod more)
  let choose := optionMapWithInput (f := fun (p : Oracle × CNF Nat × List Wire) fs =>
    BypassPairs.solveCutList (wideCap+localCap) p.1 (augment p.2.1 fs)) result completed
  exact (oracle.fst'.ite (const (some false)) choose).of_enc_eq (fun _ => rfl)

attribute [local irreducible] solveUnion AffineWidthTwo.replace widePart binaryPart in
theorem solveReduced_poly (localCap wideCap : Nat) :
    ComputableInPolyTime (fun p : Equations × CNF Nat × List Wire => solveReduced localCap wideCap p.1 p.2.1 p.2.2)
      Reduced Reply := by
  let rows := (snd G Region).fst'
  let test := unary_le' ((length_list R).comp (widePart_poly.comp rows)) (const wideCap)
  let ctx := fst Reduced G
  let f := ctx.snd'.fst'
  let binary := listAppend' (binaryPart_poly.comp f) (Cofactor.AffineHorn.asCNF_poly.comp (snd Reduced G))
  let plan := (build_poly.comp binary).prod ((widePart_poly.comp f).prod ctx.snd'.snd')
  let keep := (solveUnion_poly localCap wideCap).comp plan
  let input := AffineWidthTwo.replace_poly.comp (fst G Region)
  let code := optionElimWithInput (body := fun (p : Equations × CNF Nat × List Wire) g =>
    solveUnion localCap wideCap (build (binaryPart p.2.1 ++ AffineWidthTwo.asCNF g)) (widePart p.2.1) p.2.2)
    input (const none) keep
  apply (test.ite code (const none)).of_enc_eq
  intro p
  let done (g : Equations) := solveUnion localCap wideCap
    (build (binaryPart p.2.1 ++ AffineWidthTwo.asCNF g)) (widePart p.2.1) p.2.2
  change Reply (if (widePart p.2.1).length ≤ wideCap then (AffineWidthTwo.replace p.1).bind done else none) =
    Reply (if decide ((widePart p.2.1).length ≤ wideCap) = true then (AffineWidthTwo.replace p.1).elim none done else none)
  by_cases short : (widePart p.2.1).length ≤ wideCap
  · simp only [short,decide_true,ite_true]
    cases AffineWidthTwo.replace p.1 <;> rfl
  · simp only [short,decide_false,Bool.false_eq_true,ite_false]

theorem solveGraph_poly (localCap wideCap : Nat) :
    ComputableInPolyTime (fun p : Equations × List Wire => solveGraph localCap wideCap p.1 p.2) (encPair G Ws) Reply :=
  (solveReduced_poly localCap wideCap).comp ((fst G Ws).prod (strip_poly.comp (snd G Ws)))

attribute [local irreducible] solveGraph valid decoded in
theorem solveAt_poly (localCap wideCap : Nat) :
    ComputableInPolyTime (fun p : State × List Nat => solveAt localCap wideCap p.1 p.2) (encPair StateCode Ns) Reply := by
  let q := fst StateCode Ns
  let names := listAppend' (snd StateCode Ns) (AffineRows.labels_poly.comp q.fst')
  let input := names.prod q.snd'
  let check := valid_poly.comp input
  let result := (solveGraph_poly localCap wideCap).comp (q.fst'.prod (decoded_poly.comp input))
  exact (check.ite result (const none)).of_enc_eq (fun _ => rfl)

def attempt (width localCap wideCap : Nat) (q : State) : Option Bool :=
  (BypassRegions.candidates width q.2).findSome? (solveAt localCap wideCap q)

theorem attempt_exact {width localCap wideCap : Nat} {q : State} {b : Bool}
    (found : attempt width localCap wideCap q = some b) : b = true ↔ Satisfiable q := by
  obtain ⟨ns,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact solveAt_exact hit

theorem attempt_poly (width localCap wideCap : Nat) :
    ComputableInPolyTime (attempt width localCap wideCap) StateCode Reply :=
  findSome_poly ((BypassRegions.candidates_poly width).comp (snd G C)) (solveAt_poly localCap wideCap)

def solveCNF (width localCap wideCap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width localCap wideCap ([],f)).orElse fun _ => BypassRegions.solveCNF width localCap fallback f

theorem solveCNF_exact {width localCap wideCap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF width localCap wideCap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold solveCNF at found
  cases h : attempt width localCap wideCap ([],f) with
  | none => exact BypassRegions.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    have sat : Satisfiable ([],f) ↔ f.Satisfiable := by simp [Satisfiable,AffineSystem.Holds,CNF.Satisfiable]
    exact same ▸ ((attempt_exact h).trans sat)

attribute [local irreducible] attempt BypassRegions.solveCNF in
theorem solveCNF_poly (width localCap wideCap fallback : Nat) :
    ComputableInPolyTime (solveCNF width localCap wideCap fallback) C Reply :=
  orElse_poly ((attempt_poly width localCap wideCap).comp ((const []).prod id'))
    (BypassRegions.solveCNF_poly width localCap fallback)

end CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle
