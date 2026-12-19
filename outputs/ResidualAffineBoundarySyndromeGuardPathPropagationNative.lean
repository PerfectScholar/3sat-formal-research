import ResidualAffineBoundarySyndromeGuardPathPropagationRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseLearning (pin_poly)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire bySet clash bySet_poly clash_poly guards guards_poly valid decoded valid_poly decoded_poly)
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
private abbrev Cs := encList C
private abbrev W := encPair (encOption L) E
private abbrev Ws := encList W
private abbrev Wr := encPair Ws R
private abbrev T := encPair R W
private abbrev G := encSystem
private abbrev Gw := encPair G Ws
private abbrev Q := encPair G C
private abbrev Reply := encOption B

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem update_poly :
    ComputableInPolyTime (fun p : Clause Nat × Wire => update p.1 p.2) T (encOption W) := by
  let w := snd R W
  let ctx := fst T L
  let tag := snd T L
  let facts := ctx.fst'
  let removed := contains facts tag
  let openEdge := contains facts (flip_poly.comp tag)
  let unguarded := (optionSome W).comp ((const (encOut := encOption L) none).prod ctx.snd'.snd')
  let preserved := (optionSome W).comp ctx.snd'
  let guardedResult := removed.ite (const none) (openEdge.ite unguarded preserved)
  exact (optionElimWithInput (body := fun (p : Clause Nat × Wire) l =>
    if p.1.contains l then none else if p.1.contains (flip l) then some (none,p.2.2) else some p.2)
    w.fst' ((optionSome W).comp w) guardedResult).of_enc_eq (fun p => by
      rcases p with ⟨_,⟨_ | _,_⟩⟩ <;> rfl)

private theorem optionList_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime Option.toList (encOption enc) (encList enc) := by
  let input := encOption enc
  exact (optionElimWithInput (body := fun (_ : Option α) w => [w])
    (id' (encIn := input)) (const []) (cons' (snd input enc) (const []))).of_enc_eq
      (fun p => by cases p <;> rfl)

attribute [local irreducible] update in
theorem condition_poly :
    ComputableInPolyTime (fun p : List Wire × Clause Nat => condition p.1 p.2) Wr Ws := by
  let input := fst Wr W
  let item := update_poly.comp (input.snd'.prod (snd Wr W))
  exact (flatMapWithInput (f := fun (p : List Wire × Clause Nat) w => (update p.2 w).toList)
    (fst Ws R) ((optionList_poly W).comp item)).of_enc_eq (fun _ => by
      rw [condition,List.filterMap_eq_flatMap_toList])

attribute [local irreducible] clash bySet in
private theorem keep_poly :
    ComputableInPolyTime (fun p : (List Wire × Clause Nat) × Literal Nat => keep p.1.1 p.1.2 p.2)
      (encPair Wr L) B := by
  let ctx := fst Wr L
  let l := snd Wr L
  let prior := contains ctx.snd' l
  let one := cons' l (const [])
  let test := clash_poly.comp (bySet_poly.comp (ctx.fst'.prod one))
  exact bool_or' prior test

attribute [local irreducible] condition keep guards in
theorem step_poly : ComputableInPolyTime (fun p : List Wire × Clause Nat => step p.1 p.2) Wr R := by
  let batch := encPair Wr R
  let base := fst batch L
  let targets := guards_poly.comp (fst Ws R)
  let prepare := (condition_poly.prod (snd Ws R)).prod targets
  let inspect := keep_poly.comp (base.fst'.prod (snd batch L))
  have scan : ComputableInPolyTime
      (fun p : (List Wire × Clause Nat) × Clause Nat => p.2.filter (keep p.1.1 p.1.2)) batch R :=
    filterWithInput (snd Wr R) inspect
  exact scan.comp prepare

theorem saturate_poly : ComputableInPolyTime saturate Ws R :=
  (iterateWith_spec (step := step) id' ((length_list L).comp guards_poly) (const []) step_poly
    (fun ws _ facts => facts.Sublist (guards ws)) (fun _ => List.nil_sublist _)
    (fun ws _ facts _ _ => step_sublist ws facts) guards_poly.polyBounded_length
    (fun _ _ _ _ h => length_encList_sublist L h)).1

private theorem extendFrame_poly :
    ComputableInPolyTime (fun p : Equations × Clause Nat => extendFrame p.1 p.2) (encPair G R) G :=
  listAppend' ((map pin_poly).comp (snd G R)) (fst G R)

attribute [local irreducible] Factors.factor Factors.solveCuts XORSAT.solve bySet clash in
theorem reduced_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Equations × List Wire => reduced cap p.1 p.2) Gw Reply := by
  let ws := snd G Ws
  let badFrame := bool_not.comp (XORSAT.computableInPolyTime_solve.comp (fst G Ws))
  let noGuard := clash_poly.comp (bySet_poly.comp (ws.prod (const [])))
  let cuts := (Factors.factor_poly cap).comp ws
  let answer := optionMapWithInput (f := fun (p : Equations × List Wire) fs => Factors.solveCuts cap p.1 fs)
    cuts ((Factors.solveCuts_poly cap).comp ((fst Gw Cs).fst'.prod (snd Gw Cs)))
  exact ((bool_or' badFrame noGuard).ite (const (some false)) answer).of_enc_eq (fun _ => rfl)

attribute [local irreducible] condition saturate extendFrame reduced in
theorem solveGraph_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Equations × List Wire => solveGraph cap p.1 p.2) Gw Reply := by
  let facts := saturate_poly.comp (snd G Ws)
  let prepare := (id' (encIn := Gw)).prod facts
  let q := fst Gw R
  let pins := snd Gw R
  let frame := extendFrame_poly.comp (q.fst'.prod pins)
  let graph := condition_poly.comp (q.snd'.prod pins)
  exact ((reduced_poly cap).comp (frame.prod graph)).comp prepare

attribute [local irreducible] solveGraph valid decoded in
theorem solveAt_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × List Nat => solveAt cap p.1 p.2) (encPair Q Ns) Reply := by
  let q := fst Q Ns
  let names := listAppend' (snd Q Ns) (AffineRows.labels_poly.comp q.fst')
  let parseInput := names.prod q.snd'
  let check := valid_poly.comp parseInput
  let test := (solveGraph_poly cap).comp (q.fst'.prod (decoded_poly.comp parseInput))
  exact (check.ite test (const none)).of_enc_eq (fun _ => rfl)

def unitName (row : Clause Nat) : List Nat :=
  if row.length = 1 then [(row.headD (0,false)).1] else []

def occursOutsideUnit (f : CNF Nat) (j : Nat) : Bool :=
  f.any fun r => decide (2 ≤ r.length) && r.any (fun l => l.1 == j)

def isolatedNames (f : CNF Nat) : List Nat :=
  (f.flatMap unitName).filter fun j => !occursOutsideUnit f j

def preferred (f : CNF Nat) : List Nat := Factors.leadNames f ++ isolatedNames f

def candidates (width : Nat) (f : CNF Nat) : List (List Nat) :=
  preferred f :: Factors.candidates width f

private theorem unitName_poly : ComputableInPolyTime unitName R Ns := by
  let isUnit := decide_eq' (length_list L) (const (encOut := encUnary) 1)
  let head := headD (encA := L) (encL := R) (0,false)
  exact (isUnit.ite (cons' head.fst' (const [])) (const [])).of_enc_eq
    (fun _ => by simp only [unitName,decide_eq_true_eq])

private theorem occursOutsideUnit_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => occursOutsideUnit p.1 p.2) (encPair C N) B := by
  let input := encPair C N
  let each := encPair input R
  let ctx := fst each L
  let l := snd each L
  let r := snd input R
  let wide := unary_le' (const (encOut := encUnary) 2) ((length_list L).comp r)
  let found := anyWithInput (test := fun (p : (CNF Nat × Nat) × Clause Nat) l => l.1 == p.1.2)
    r (beq l.fst' ctx.fst'.snd')
  exact anyWithInput (test := fun (p : CNF Nat × Nat) r =>
    decide (2 ≤ r.length) && r.any (fun l => l.1 == p.2)) (fst C N) (bool_and' wide found)

theorem preferred_poly : ComputableInPolyTime preferred C Ns := by
  let unitNames := flatMapWithInput (f := fun (_ : CNF Nat) r => unitName r) id' (unitName_poly.comp (snd C R))
  let isolated := filterWithInput (test := fun (f : CNF Nat) n => !occursOutsideUnit f n)
    unitNames (bool_not.comp occursOutsideUnit_poly)
  exact listAppend' Factors.leadNames_poly isolated

private theorem candidates_poly (width : Nat) :
    ComputableInPolyTime (candidates width) C (encList Ns) :=
  cons' preferred_poly (cons' Factors.leadNames_poly ((scopes_poly width).comp (CNF.computableInPolyTime_distinctVars N)))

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

theorem attempt_poly (width cap : Nat) : ComputableInPolyTime (attempt width cap) Q Reply :=
  findSome_poly ((candidates_poly width).comp (snd G C)) (solveAt_poly cap)

def afterClosure (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f)).orElse fun _ => Factors.solveCNF width cap fallback f

def solveCNF (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap ([],f)).orElse fun _ => afterClosure width cap fallback f

private theorem afterClosure_exact {width cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : afterClosure width cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold afterClosure at found
  cases h : attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f) with
  | none => exact Factors.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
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

attribute [local irreducible] attempt CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure Factors.solveCNF in
theorem solveCNF_poly (width cap fallback : Nat) : ComputableInPolyTime (solveCNF width cap fallback) C Reply := by
  have last : ComputableInPolyTime (afterClosure width cap fallback) C Reply :=
    orElse_poly ((attempt_poly width cap).comp closure_poly) (Factors.solveCNF_poly width cap fallback)
  exact orElse_poly ((attempt_poly width cap).comp ((const []).prod id')) last

end CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation
