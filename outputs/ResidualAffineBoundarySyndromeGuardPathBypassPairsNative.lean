import ResidualAffineBoundarySyndromeGuardPathBypassPairsRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK pinOK_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire Edge valid decoded valid_poly decoded_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial (closure_sat closure_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev G := encSystem
private abbrev W := encPair (encOption L) E
private abbrev Ws := encList W
private abbrev Q := encPair Ws Ns
private abbrev WsN := encPair Ws N
private abbrev O := encOracle
private abbrev P := encPair O R
private abbrev Job := encPair P C
private abbrev Reply := encOption B
private abbrev Cs := encList C
private abbrev StateCode := encPair G C
private abbrev ReducedCode := encPair C Ws
private abbrev FrameJob := encPair G ReducedCode

private theorem removable_poly :
    ComputableInPolyTime (fun p : List Wire × Nat => removable p.1 p.2) WsN B := by
  let pivot := snd Ws N
  let ctx := fst WsN W
  let v := ctx.snd'
  let e := (snd WsN W).snd'
  let localTest := bool_or' (bool_not.comp (bool_or' (beq e.fst' v) (beq e.snd' v)))
    (bool_or' (beq e ((const 0).prod v)) (beq e (v.prod (const 1))))
  have checked : ComputableInPolyTime (fun p : (List Wire × Nat) × Wire =>
      !touches p.1.2 p.2.2 || contributes p.1.2 p.2.2) (encPair WsN W) B :=
    localTest.of_enc_eq (fun _ => by simp only [touches,contributes,Function.comp_apply])
  let scan := allWithInput (test := fun (p : List Wire × Nat) w =>
    !touches p.2 w.2 || contributes p.2 w.2) (fst Ws N) checked
  let interior := bool_and' (bool_not.comp (beq pivot (const 0))) (bool_not.comp (beq pivot (const 1)))
  exact (bool_and' interior scan).of_enc_eq (fun _ => rfl)

theorem pivots_poly : ComputableInPolyTime pivots Ws Ns :=
  filterWithInput (test := removable) Factors.vertices_poly removable_poly

theorem retained_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => retained p.1 p.2) Q Ws := by
  let ps := (fst Q W).snd'
  let e := (snd Q W).snd'
  exact filterWithInput (test := fun (p : List Wire × List Nat) w =>
    !p.2.contains w.2.1 && !p.2.contains w.2.2) (fst Ws Ns)
    (bool_and' (bool_not.comp (contains ps e.fst')) (bool_not.comp (contains ps e.snd')))

private theorem wireFilter_poly :
    ComputableInPolyTime (fun p : List Wire × Edge => p.1.filter (fun w => w.2 == p.2))
      (encPair Ws E) Ws := by
  let input := encPair Ws E
  exact filterWithInput (test := fun (p : List Wire × Edge) w => w.2 == p.2) (fst Ws E)
    (beq (snd input W).snd' (fst input W).snd')

private theorem optionList_poly : ComputableInPolyTime Option.toList (encOption L) R := by
  let input := encOption L
  exact (optionElimWithInput (body := fun (_ : Option (Literal Nat)) w => [w])
    (id' (encIn := input)) (const []) (cons' (snd input L) (const []))).of_enc_eq
      (fun p => by cases p <;> rfl)

private theorem clausePair_poly :
    ComputableInPolyTime (fun p : Wire × Wire => clausePair p.1 p.2) (encPair W W) R :=
  listAppend' (optionList_poly.comp (fst W W).fst') (optionList_poly.comp (snd W W).fst')

private theorem connect_poly :
    ComputableInPolyTime (fun p : List Wire × List Wire => connect p.1 p.2) (encPair Ws Ws) C := by
  let inp := encPair Ws Ws
  let one := encPair inp W
  let head := (fst one W).snd'
  let tail := snd one W
  let combine := clausePair_poly.comp (head.prod tail)
  let mapped := mapWithInput (f := fun (p : (List Wire × List Wire) × Wire) z => clausePair p.2 z)
    (fst inp W).snd' combine
  exact flatMapWithInput (f := fun (p : List Wire × List Wire) w => p.2.map (clausePair w))
    (fst Ws Ws) mapped

theorem charges_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => charges p.1 p.2) Q C := by
  let w := (fst Q N).fst'
  let v := snd Q N
  let front := wireFilter_poly.comp (w.prod ((const 0).prod v))
  let back := wireFilter_poly.comp (w.prod (v.prod (const 1)))
  exact (AutarkyProfile.dedup_poly R).comp
    (flatMapWithInput (f := fun (p : List Wire × List Nat) v => connect (entrances p.1 v) (exits p.1 v))
      (snd Ws Ns) (connect_poly.comp (front.prod back)))

attribute [local irreducible] ComputableInPolyTime encPair encList charges retained pivots in
theorem strip_poly : ComputableInPolyTime strip Ws ReducedCode := by
  have pair : ComputableInPolyTime
      (fun p : List Wire × List Nat => (charges p.1 p.2,retained p.1 p.2)) Q ReducedCode :=
    charges_poly.prod retained_poly
  exact pair.comp ((id' (encIn := Ws)).prod pivots_poly)

attribute [local irreducible] pinOK in
theorem solveBlock_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Oracle × Clause Nat) × CNF Nat => solveBlock cap p.1.1 p.1.2 p.2) Job B := by
  let rows := snd P C
  let atEnd := (listIsEmpty' R).comp rows
  let final := pinOK_poly.comp (fst P C)
  induction cap with
  | zero => exact (atEnd.ite final (const false)).of_enc_eq (fun _ => rfl)
  | succ n ih =>
    let ctx := fst Job L
    let l := snd Job L
    let state := ctx.fst'.fst'.prod (cons' l ctx.fst'.snd')
    let step := ih.comp (state.prod ((listTail R).comp ctx.snd'))
    let first := (headD (encA := R) (encL := C) []).comp rows
    let any := anyWithInput (test := fun (p : (Oracle × Clause Nat) × CNF Nat) l =>
      solveBlock n p.1.1 (l :: p.1.2) p.2.tail) first step
    exact (atEnd.ite final any).of_enc_eq (fun _ => rfl)

theorem solveCutList_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Oracle × Factors.Cuts => solveCutList cap p.1 p.2) (encPair O Cs) B := by
  let input := encPair O Cs
  let ctx := fst input C
  let test := (solveBlock_poly cap).comp ((ctx.fst'.prod (const [])).prod (snd input C))
  exact anyWithInput (test := fun (p : Oracle × Factors.Cuts) f => solveBlock cap p.1 [] f) (snd O Cs) test

attribute [local irreducible] Factors.factor solveCutList in
theorem solveOracle_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Oracle × List Wire => solveOracle cap p.1 p.2) (encPair O Ws) Reply := by
  let input := encPair O Ws
  let reductions := (Factors.factor_poly cap).comp (snd O Ws)
  let mapped := optionMapWithInput (f := fun (p : Oracle × List Wire) fs => solveCutList cap p.1 fs)
    reductions ((solveCutList_poly cap).comp ((fst input Cs).fst'.prod (snd input Cs)))
  exact ((fst O Ws).fst'.ite (const (some false)) mapped).of_enc_eq (fun _ => rfl)

attribute [local irreducible] solveOracle AffineWidthTwo.replace in
theorem solveReduced_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Equations × CNF Nat × List Wire => solveReduced cap p.1 p.2.1 p.2.2)
      FrameJob Reply := by
  let ctx := fst FrameJob G
  let compiled := AffineWidthTwo.replace_poly.comp (fst G ReducedCode)
  let binary := listAppend' ctx.snd'.fst' (Cofactor.AffineHorn.asCNF_poly.comp (snd FrameJob G))
  let answer := (solveOracle_poly cap).comp ((build_poly.comp binary).prod ctx.snd'.snd')
  let code := optionElimWithInput (body := fun (p : Equations × CNF Nat × List Wire) g =>
    solveOracle cap (build (p.2.1 ++ AffineWidthTwo.asCNF g)) p.2.2) compiled (const none) answer
  apply code.of_enc_eq
  intro p
  let finish (g : Equations) := solveOracle cap (build (p.2.1 ++ AffineWidthTwo.asCNF g)) p.2.2
  change Reply ((AffineWidthTwo.replace p.1).bind finish) = Reply ((AffineWidthTwo.replace p.1).elim none finish)
  cases AffineWidthTwo.replace p.1 <;> rfl

theorem solveGraph_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Equations × List Wire => solveGraph cap p.1 p.2) (encPair G Ws) Reply :=
  (solveReduced_poly cap).comp ((fst G Ws).prod (strip_poly.comp (snd G Ws)))

attribute [local irreducible] solveGraph valid decoded in
theorem solveAt_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × List Nat => solveAt cap p.1 p.2) (encPair StateCode Ns) Reply := by
  let q := fst StateCode Ns
  let names := listAppend' (snd StateCode Ns) (AffineRows.labels_poly.comp q.fst')
  let input := names.prod q.snd'
  let check := valid_poly.comp input
  let result := (solveGraph_poly cap).comp (q.fst'.prod (decoded_poly.comp input))
  exact (check.ite result (const none)).of_enc_eq (fun _ => rfl)

def front (c : Clause Nat) : List Nat :=
  if 2 ≤ c.length then [(c.headD (0,false)).1] else []

def names (f : CNF Nat) : List Nat := (f.flatMap front).dedup

def candidates (width : Nat) (f : CNF Nat) : List (List Nat) :=
  names f :: Propagation.candidates width f

private theorem front_poly : ComputableInPolyTime front R Ns := by
  let wide := unary_le' (const (encOut := encUnary) 2) (length_list L)
  let first := headD (encA := L) (encL := R) (0,false)
  exact (wide.ite (cons' first.fst' (const [])) (const [])).of_enc_eq
    (fun _ => by simp only [front,decide_eq_true_eq])

theorem names_poly : ComputableInPolyTime names C Ns :=
  (AutarkyProfile.dedup_poly N).comp (flatMapWithInput (f := fun (_ : CNF Nat) r => front r)
    id' (front_poly.comp (snd C R)))

theorem candidates_poly (width : Nat) : ComputableInPolyTime (candidates width) C (encList Ns) := by
  let prior := cons' Propagation.preferred_poly (cons' Factors.leadNames_poly
    ((scopes_poly width).comp (CNF.computableInPolyTime_distinctVars N)))
  exact cons' names_poly prior

def attempt (width cap : Nat) (q : State) : Option Bool :=
  (candidates width q.2).findSome? (solveAt cap q)

theorem attempt_exact {width cap : Nat} {q : State} {b : Bool} (found : attempt width cap q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨ns,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact solveAt_exact hit

theorem attempt_discovers {width cap : Nat} {q : State} {ns : List Nat}
    (listed : ns ∈ candidates width q.2) (hit : (solveAt cap q ns).isSome = true) :
    (attempt width cap q).isSome = true := by
  cases h : attempt width cap q with
  | some b => rfl
  | none =>
    have miss := List.findSome?_eq_none_iff.mp h ns listed
    simp [miss] at hit

theorem attempt_poly (width cap : Nat) :
    ComputableInPolyTime (attempt width cap) StateCode Reply :=
  findSome_poly ((candidates_poly width).comp (snd G C)) (solveAt_poly cap)

def afterClosure (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f)).orElse fun _ => Propagation.solveCNF width cap fallback f

def solveCNF (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap ([],f)).orElse fun _ => afterClosure width cap fallback f

private theorem afterClosure_exact {width cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : afterClosure width cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold afterClosure at found
  cases h : attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f) with
  | none => exact Propagation.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    exact same ▸ ((attempt_exact h).trans (closure_sat f))

theorem solveCNF_exact {width cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF width cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold solveCNF at found
  cases h : attempt width cap ([],f) with
  | none => exact afterClosure_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    have sat : Satisfiable ([],f) ↔ f.Satisfiable := by simp [Satisfiable,AffineSystem.Holds,CNF.Satisfiable]
    exact same ▸ ((attempt_exact h).trans sat)

attribute [local irreducible] attempt CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure Propagation.solveCNF in
theorem solveCNF_poly (width cap fallback : Nat) : ComputableInPolyTime (solveCNF width cap fallback) C Reply := by
  have last : ComputableInPolyTime (afterClosure width cap fallback) C Reply :=
    orElse_poly ((attempt_poly width cap).comp closure_poly) (Propagation.solveCNF_poly width cap fallback)
  exact orElse_poly ((attempt_poly width cap).comp ((const []).prod id')) last

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs
