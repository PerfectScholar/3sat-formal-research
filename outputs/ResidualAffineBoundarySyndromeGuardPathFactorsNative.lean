import ResidualAffineBoundarySyndromeGuardPathFactorsRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Factors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Edge Wire full clash clash_poly valid decoded valid_poly decoded_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial (closure_sat closure_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev W := encPair (encOption L) E
private abbrev Ws := encList W
private abbrev P := encPair E C
private abbrev Ps := encList P
private abbrev Cs := encList C
private abbrev G := encSystem
private abbrev Q := encPair G C
private abbrev U := encPair Ws E
private abbrev O := encOption Cs
private abbrev Reply := encOption B

private theorem plusTwo_poly : ComputableInPolyTime (fun x : Nat => x+2) N N := binary_add' id' (const 2)

private theorem liftWire_poly : ComputableInPolyTime liftWire W W :=
  let ends := snd (encOption L) E
  (fst (encOption L) E).prod ((plusTwo_poly.comp ends.fst').prod (plusTwo_poly.comp ends.snd'))

theorem localize_poly :
    ComputableInPolyTime (fun p : List Wire × Edge => localize p.1 p.2.1 p.2.2) U Ws := by
  let u := plusTwo_poly.comp (snd Ws E).fst'
  let v := plusTwo_poly.comp (snd Ws E).snd'
  let front := (const (encOut := encOption L) none).prod ((const (encOut := N) 0).prod u)
  let rear := (const (encOut := encOption L) none).prod (v.prod (const (encOut := N) 1))
  exact cons' front (cons' rear ((map liftWire_poly).comp (fst Ws E)))

private theorem full_poly : ComputableInPolyTime full Ws Es := map (snd (encOption L) E)

private theorem prune_poly :
    ComputableInPolyTime (fun p : List Wire × Nat => prune p.1 p.2) (encPair Ws N) Ws := by
  let a := encPair Ws N
  let pivot := (fst a W).snd'
  let edge := (snd a W).snd'
  let source := bool_not.comp (beq edge.fst' pivot)
  let target := bool_not.comp (beq edge.snd' pivot)
  have test : ComputableInPolyTime (fun p : (List Wire × Nat) × Wire => away p.1.2 p.2.2)
      (encPair a W) B := (bool_and' source target).of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (p : List Wire × Nat) w => away p.2 w.2) (fst Ws N)
    test

attribute [local irreducible] prune full localize clash in
theorem precedes_poly :
    ComputableInPolyTime (fun p : List Wire × Edge => precedes p.1 p.2.1 p.2.2) U B := by
  let ends := snd Ws E
  let first := beq ends.fst' (const 0)
  let same := beq ends.fst' ends.snd'
  let pruned := prune_poly.comp ((fst Ws E).prod ends.fst')
  let test := clash_poly.comp (full_poly.comp (localize_poly.comp (pruned.prod ((const 0).prod ends.snd'))))
  exact (bool_or' (bool_or' first same) (bool_not.comp test)).of_enc_eq (fun _ => rfl)

theorem vertices_poly : ComputableInPolyTime vertices Ws Ns := by
  let edge := (snd Ws W).snd'
  let endpoints := cons' edge.fst' (cons' edge.snd' (const []))
  let body := flatMapWithInput (f := fun (_ : List Wire) (w : Wire) => [w.2.1,w.2.2]) id' endpoints
  exact (AutarkyProfile.dedup_poly N).comp (cons' (const 0) (cons' (const 1) body))

private theorem pairs_poly : ComputableInPolyTime pairs Ns Es := by
  let each := mapWithInput (f := fun (p : List Nat × Nat) v => (p.2,v))
    (fst Ns N) ((fst (encPair Ns N) N).snd'.prod (snd (encPair Ns N) N))
  exact flatMapWithInput (f := fun (ns : List Nat) u => ns.map (u, ·)) id' each

attribute [local irreducible] precedes summarize localize in
theorem block_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Wire × Edge => block cap p.1 p.2) U (encOption P) := by
  let pair := snd Ws E
  let holdsRight := precedes_poly.comp ((fst Ws E).prod (pair.snd'.prod (const 1)))
  let query := (summarize_poly cap).comp localize_poly
  let done := optionMapWithInput (f := fun (p : List Wire × Edge) f => (p.2,f)) query
    (((fst U C).snd').prod (snd U C))
  exact ((bool_and' precedes_poly holdsRight).ite done (const none)).of_enc_eq (fun _ => rfl)

private theorem singletonOption_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime Option.toList (encOption enc) (encList enc) := by
  let input := encOption enc
  exact (optionElimWithInput (body := fun (_ : Option α) e => [e]) (id' (encIn := input))
    (const []) (cons' (snd input enc) (const []))).of_enc_eq (fun p => by cases p <;> rfl)

attribute [local irreducible] block in
theorem blocks_poly (cap : Nat) : ComputableInPolyTime (blocks cap) Ws Ps :=
  (flatMapWithInput (f := fun (ws : List Wire) e => (block cap ws e).toList)
    (pairs_poly.comp vertices_poly) ((singletonOption_poly P).comp (block_poly cap))).of_enc_eq
    (fun _ => by rw [blocks,List.filterMap_eq_flatMap_toList]; rfl)

attribute [local irreducible] clash network blocks in
theorem factor_poly (cap : Nat) : ComputableInPolyTime (factor cap) Ws O := by
  have net : ComputableInPolyTime network Ps Es := by
    unfold network
    exact map (fst E C)
  let names := (optionSome Cs).comp (map (snd E C))
  let test := clash_poly.comp net
  exact ((test.ite names (const none)).comp (blocks_poly cap)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] valid decoded factor in
theorem discover_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Nat × CNF Nat => discover cap p.1 p.2) (encPair Ns C) O :=
  (valid_poly.ite ((factor_poly cap).comp decoded_poly) (const none)).of_enc_eq (fun _ => rfl)

theorem solveCuts_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Equations × Cuts => solveCuts cap p.1 p.2) (encPair G Cs) B :=
  let ctx := fst (encPair G Cs) C
  anyWithInput (test := fun (p : Equations × Cuts) f => solveProjected cap p.1 f) (snd G Cs)
    ((solveProjected_poly cap).comp (ctx.fst'.prod (snd (encPair G Cs) C)))

attribute [local irreducible] discover solveCuts in
theorem solveAt_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × List Nat => solveAt cap p.1 p.2) (encPair Q Ns) Reply := by
  let q := fst Q Ns
  let names := listAppend' (snd Q Ns) (AffineRows.labels_poly.comp q.fst')
  let reduced := (discover_poly cap).comp (names.prod q.snd')
  let ctx := fst (encPair Q Ns) Cs
  exact optionMapWithInput (f := fun (p : State × List Nat) fs => solveCuts cap p.1.1 fs)
    reduced ((solveCuts_poly cap).comp (ctx.fst'.fst'.prod (snd (encPair Q Ns) Cs)))

def leadGuard (r : Clause Nat) : List Nat :=
  if 3 ≤ r.length then [(r.headD (0,false)).1] else []

def leadNames (f : CNF Nat) : List Nat := (f.flatMap leadGuard).dedup

def candidates (width : Nat) (f : CNF Nat) : List (List Nat) :=
  leadNames f :: CanonicalResidual.PhaseJoin.GuardPathProjection.scopes width f.distinctVars

private theorem leadGuard_poly : ComputableInPolyTime leadGuard R Ns := by
  let wide := unary_le' (const (encOut := encUnary) 3) (length_list L)
  let head := headD (encA := L) (encL := R) (0,false)
  exact (wide.ite (cons' head.fst' (const [])) (const [])).of_enc_eq
    (fun _ => by simp only [leadGuard,decide_eq_true_eq])

theorem leadNames_poly : ComputableInPolyTime leadNames C Ns :=
  (AutarkyProfile.dedup_poly N).comp
    (flatMapWithInput (f := fun (_ : CNF Nat) r => leadGuard r) id'
      (leadGuard_poly.comp (snd C R)))

private theorem candidates_poly (width : Nat) :
    ComputableInPolyTime (candidates width) C (encList Ns) :=
  cons' leadNames_poly ((scopes_poly width).comp (CNF.computableInPolyTime_distinctVars N))

def attempt (width cap : Nat) (q : State) : Option Bool :=
  (candidates width q.2).findSome? (solveAt cap q)

theorem attempt_exact {width cap : Nat} {q : State} {b : Bool} (found : attempt width cap q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨ns,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact solveAt_exact hit

theorem attempt_discovers {width cap : Nat} {q : State} {ns : List Nat}
    (seen : ns ∈ candidates width q.2) {gs : Cuts}
    (found : discover cap (visible q.1 ns) q.2 = some gs) : (attempt width cap q).isSome = true := by
  cases h : attempt width cap q with
  | some b => rfl
  | none =>
    have miss := List.findSome?_eq_none_iff.mp h ns seen
    simp [solveAt,found] at miss

theorem attempt_poly (width cap : Nat) : ComputableInPolyTime (attempt width cap) Q Reply :=
  findSome_poly ((candidates_poly width).comp (snd G C)) (solveAt_poly cap)

def afterClosure (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f)).orElse fun _ =>
    CanonicalResidual.PhaseJoin.GuardPathProjection.solveCNF width cap fallback f

def solveCNF (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap ([],f)).orElse fun _ => afterClosure width cap fallback f

private theorem afterClosure_exact {width cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : afterClosure width cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold afterClosure at found
  cases h : attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f) with
  | none => exact CanonicalResidual.PhaseJoin.GuardPathProjection.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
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

attribute [local irreducible] attempt CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure CanonicalResidual.PhaseJoin.GuardPathProjection.solveCNF in
theorem solveCNF_poly (width cap fallback : Nat) : ComputableInPolyTime (solveCNF width cap fallback) C Reply := by
  have last : ComputableInPolyTime (afterClosure width cap fallback) C Reply :=
    orElse_poly ((attempt_poly width cap).comp closure_poly) (CanonicalResidual.PhaseJoin.GuardPathProjection.solveCNF_poly width cap fallback)
  exact orElse_poly ((attempt_poly width cap).comp ((const []).prod id')) last

end CanonicalResidual.PhaseJoin.GuardPathProjection.Factors
