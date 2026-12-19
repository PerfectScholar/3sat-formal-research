import ResidualAffineBoundarySyndromeGuardPathBypassRegionsRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly precedes_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire Edge Graph valid decoded valid_poly decoded_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial (closure_sat closure_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 900000
set_option maxRecDepth 4300

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev G := encSystem
private abbrev W := encPair (encOption L) E
private abbrev Ws := encList W
private abbrev Q := encPair Ws Ns
private abbrev O := encOracle
private abbrev Frame := encPair O Ns
private abbrev Exits := encPair O Ws
private abbrev Query := encPair Exits W
private abbrev Both := encPair Exits Ws
private abbrev Reply := encOption B
private abbrev StateCode := encPair G C
private abbrev Reduced := encPair C Ws
private abbrev ReducedFrame := encPair G Reduced

private theorem relation_poly : ComputableInPolyTime relation Es C := by
  have row : ComputableInPolyTime
      (fun e : Edge => [(e.1,false),(e.2,true)]) E R :=
    cons' ((fst N N).prod (const (encOut := B) false))
      (cons' ((snd N N).prod (const (encOut := B) true)) (const []))
  exact map row

theorem table_poly : ComputableInPolyTime table Es O := build_poly.comp relation_poly

theorem reads_poly : ComputableInPolyTime (fun p : Oracle × Edge => reads p.1 p.2.1 p.2.2) (encPair O E) B := by
  let sign := (id' (encIn := N)).prod (const (encOut := B) true)
  let pair := (sign.comp (fst N N)).prod (sign.comp (snd N N))
  exact precedes_poly.comp ((fst O E).prod (pair.comp (snd O E)))

private theorem inner_poly : ComputableInPolyTime inner N B := by
  let left := bool_not.comp (beq id' (const (encOut := N) 0))
  let right := bool_not.comp (beq id' (const (encOut := N) 1))
  exact bool_and' left right

private theorem internal_poly : ComputableInPolyTime internal W B := by
  let e := snd (encOption L) E
  exact bool_and' (inner_poly.comp e.fst') (inner_poly.comp e.snd')

theorem insideWires_poly : ComputableInPolyTime insideWires Ws Ws := filter internal_poly

theorem weak_poly : ComputableInPolyTime weak Ws Es := by
  let w := (snd Ws W).snd'
  let reversed := w.snd'.prod w.fst'
  let pair := cons' w (cons' reversed (const []))
  exact flatMapWithInput (f := fun (_ : List Wire) w => reversePair w) insideWires_poly pair

theorem marked_poly : ComputableInPolyTime marked Ws Ns := by
  let w := id' (encIn := W)
  let tagged := filter (optionIsSome w.fst')
  exact (map w.snd'.fst').comp (tagged.comp insideWires_poly)

theorem canRemove_poly :
    ComputableInPolyTime (fun p : (Oracle × List Nat) × Nat => canRemove p.1.1 p.1.2 p.2)
      (encPair Frame N) B := by
  let j := encPair Frame N
  let item := fst j N
  let ctx := item.fst'
  let scan := reads_poly.comp (ctx.fst'.prod (item.snd'.prod (snd j N)))
  let any := anyWithInput (test := fun (q : (Oracle × List Nat) × Nat) s => reads q.1.1 q.2 s)
    (fst Frame N).snd' scan
  exact bool_and' (inner_poly.comp (snd Frame N)) (bool_not.comp any)

attribute [local irreducible] ComputableInPolyTime encPair encList canRemove table weak marked Factors.vertices in
theorem ports_poly : ComputableInPolyTime ports Ws Ns := by
  let j := encPair Frame Ns
  let ctx := fst j N
  let scan := canRemove_poly.comp (ctx.fst'.prod (snd j N))
  have choose : ComputableInPolyTime
      (fun p : (Oracle × List Nat) × List Nat => p.2.filter (canRemove p.1.1 p.1.2)) j Ns :=
    filterWithInput (snd Frame Ns) scan
  let ready := ((table_poly.comp weak_poly).prod marked_poly).prod Factors.vertices_poly
  exact choose.comp ready

theorem core_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => core p.1 p.2) Q Es := by
  let ps := (fst Q W).snd'
  let e := (snd Q W).snd'
  have scan : ComputableInPolyTime
      (fun p : List Wire × List Nat => p.1.filter (fun w => p.2.contains w.2.1 && p.2.contains w.2.2)) Q Ws :=
    filterWithInput (fst Ws Ns) (bool_and' (contains ps e.fst') (contains ps e.snd'))
  exact (map (snd (encOption L) E)).comp scan

theorem entering_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => entering p.1 p.2) Q Ws := by
  let ps := (fst Q W).snd'
  let e := (snd Q W).snd'
  exact filterWithInput (fst Ws Ns) (bool_and' (beq e.fst' (const 0)) (contains ps e.snd'))

theorem leaving_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => leaving p.1 p.2) Q Ws := by
  let ps := (fst Q W).snd'
  let e := (snd Q W).snd'
  exact filterWithInput (fst Ws Ns) (bool_and' (contains ps e.fst') (beq e.snd' (const 1)))

theorem optionList_poly : ComputableInPolyTime Option.toList (encOption L) R := by
  let input := encOption L
  exact (optionElimWithInput (body := fun (_ : Option (Literal Nat)) w => [w])
    (id' (encIn := input)) (const []) (cons' (snd input L) (const []))).of_enc_eq
      (fun p => by cases p <;> rfl)

private theorem clausePair_poly :
    ComputableInPolyTime (fun p : Wire × Wire => BypassPairs.clausePair p.1 p.2) (encPair W W) R :=
  listAppend' (optionList_poly.comp (fst W W).fst') (optionList_poly.comp (snd W W).fst')

attribute [local irreducible] reads in
private theorem fromEntry_poly :
    ComputableInPolyTime (fun p : (Oracle × List Wire) × Wire => fromEntry p.1.1 p.1.2 p.2) Query C := by
  let ctx := fst Query W
  let source := ctx.snd'
  let dest := snd Query W
  let attachment := source.snd'.snd'.prod dest.snd'.fst'
  let yes := reads_poly.comp (ctx.fst'.fst'.prod attachment)
  have hits : ComputableInPolyTime
      (fun p : (Oracle × List Wire) × Wire => p.1.2.filter (fun z => reads p.1.1 p.2.2.2 z.2.1)) Query Ws :=
    filterWithInput (fst Exits W).snd' yes
  exact mapWithInput (f := fun (p : (Oracle × List Wire) × Wire) z => BypassPairs.clausePair p.2 z)
    hits (clausePair_poly.comp (source.prod dest))

attribute [local irreducible] ComputableInPolyTime encPair encList fromEntry in
theorem pairTable_poly :
    ComputableInPolyTime (fun p : (Oracle × List Wire) × List Wire => pairTable p.1.1 p.2 p.1.2) Both C := by
  let p := fst Both W
  let body := fromEntry_poly.comp (p.fst'.prod (snd Both W))
  have gather : ComputableInPolyTime
      (fun p : (Oracle × List Wire) × List Wire => p.2.flatMap (fromEntry p.1.1 p.1.2)) Both C :=
    flatMapWithInput (snd Exits Ws) body
  exact (AutarkyProfile.dedup_poly R).comp gather

attribute [local irreducible] ComputableInPolyTime encPair encList pairTable table core entering leaving in
theorem charges_poly :
    ComputableInPolyTime (fun p : List Wire × List Nat => charges p.1 p.2) Q C := by
  let compiled := table_poly.comp core_poly
  have inputs : ComputableInPolyTime
      (fun p : List Wire × List Nat => ((table (core p.1 p.2),leaving p.1 p.2),entering p.1 p.2)) Q Both :=
    (compiled.prod leaving_poly).prod entering_poly
  exact pairTable_poly.comp inputs

attribute [local irreducible] ComputableInPolyTime encPair encList charges BypassPairs.retained ports in
theorem strip_poly : ComputableInPolyTime strip Ws Reduced := by
  have plan : ComputableInPolyTime
      (fun p : List Wire × List Nat => (charges p.1 p.2,BypassPairs.retained p.1 p.2)) Q Reduced :=
    charges_poly.prod BypassPairs.retained_poly
  exact plan.comp ((id' (encIn := Ws)).prod ports_poly)

theorem solveGraph_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Equations × List Wire => solveGraph cap p.1 p.2) (encPair G Ws) Reply :=
  (BypassPairs.solveReduced_poly cap).comp ((fst G Ws).prod (strip_poly.comp (snd G Ws)))

attribute [local irreducible] solveGraph valid decoded in
theorem solveAt_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × List Nat => solveAt cap p.1 p.2) (encPair StateCode Ns) Reply := by
  let q := fst StateCode Ns
  let names := listAppend' (snd StateCode Ns) (AffineRows.labels_poly.comp q.fst')
  let input := names.prod q.snd'
  let check := valid_poly.comp input
  let result := (solveGraph_poly cap).comp (q.fst'.prod (decoded_poly.comp input))
  exact (check.ite result (const none)).of_enc_eq (fun _ => rfl)

def candidates (width : Nat) (f : CNF Nat) : List (List Nat) :=
  Factors.leadNames f :: BypassPairs.candidates width f

theorem candidates_poly (width : Nat) : ComputableInPolyTime (candidates width) C (encList Ns) :=
  cons' Factors.leadNames_poly (BypassPairs.candidates_poly width)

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

theorem attempt_poly (width cap : Nat) : ComputableInPolyTime (attempt width cap) StateCode Reply :=
  findSome_poly ((candidates_poly width).comp (snd G C)) (solveAt_poly cap)

def afterClosure (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f)).orElse fun _ => BypassPairs.solveCNF width cap fallback f

def solveCNF (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap ([],f)).orElse fun _ => afterClosure width cap fallback f

private theorem afterClosure_exact {width cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : afterClosure width cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold afterClosure at found
  cases h : attempt width cap (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure f) with
  | none => exact BypassPairs.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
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

attribute [local irreducible] attempt CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure BypassPairs.solveCNF in
theorem solveCNF_poly (width cap fallback : Nat) : ComputableInPolyTime (solveCNF width cap fallback) C Reply := by
  have last : ComputableInPolyTime (afterClosure width cap fallback) C Reply :=
    orElse_poly ((attempt_poly width cap).comp closure_poly) (BypassPairs.solveCNF_poly width cap fallback)
  exact orElse_poly ((attempt_poly width cap).comp ((const []).prod id')) last

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions
