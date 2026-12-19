import ResidualAffineBoundarySyndromeGuardPathChoicePairProjection

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoicePairProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domain Domains)
open PairCompatibility (Board Vertex Endpoint Pair allowed interacts endpoints liveRows prepare inspect
  allowed_poly interacts_poly endpoints_poly live_rows_poly prepare_poly inspect_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1650000
set_option maxRecDepth 4600

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encList R
private abbrev Ds := encList D
private abbrev V := encPair N D
private abbrev Vs := encList V
private abbrev E := encPair N R
private abbrev Es := encList E
private abbrev P := encPair E E
private abbrev Ps := encList P
private abbrev S := encPair Vs Ps
private abbrev Q := encPair V V
private abbrev W := encPair S Q
private abbrev J := encPair R R
private abbrev Js := encList J
private abbrev F := encPair Vs (encPair Js Vs)
private abbrev WF := encPair W F
private abbrev OS := encOption S
private abbrev O := encOracle
private abbrev Answer := encOption B

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem outside_poly : ComputableInPolyTime (fun t : Task => outside t.1 t.2) W Vs := by
  let src := (fst W V).snd'
  let v := (snd W V).fst'
  let test := bool_and' (bool_not.comp (beq v src.fst'.fst')) (bool_not.comp (beq v src.snd'.fst'))
  exact filterWithInput (test := fun (t : Task) (v : Vertex) => (v.1 != t.2.1.1) && (v.1 != t.2.2.1))
    (fst S Q).fst' test

private abbrev Join := encPair (encPair W R) D

attribute [local irreducible] ComputableInPolyTime encPair encList allowed in
theorem joinsWith_poly : ComputableInPolyTime
    (fun t : (Task × Clause Nat) × Domain => joinsWith t.1.1.1 t.1.1.2 t.1.2 t.2) Join Js := by
  let src := fst Join R
  let task := src.fst'.fst'
  let p := src.fst'.snd'
  let q := snd Join R
  let test := allowed_poly.comp (task.fst'.prod
    ((task.snd'.fst'.fst'.prod p).prod (task.snd'.snd'.fst'.prod q)))
  let offers := filterWithInput (test := fun (t : (Task × Clause Nat) × Domain) q =>
    allowed t.1.1.1 (t.1.1.2.1.1,t.1.2) (t.1.1.2.2.1,q)) (snd (encPair W R) D) test
  exact mapWithInput (f := fun (t : (Task × Clause Nat) × Domain) q => (t.1.2,q)) offers (p.prod q)

attribute [local irreducible] ComputableInPolyTime encPair encList joinsWith in
theorem joints_poly : ComputableInPolyTime (fun t : Task => joints t.1 t.2) W Js := by
  let src := fst W R
  let right := live_rows_poly.comp (src.fst'.prod src.snd'.snd')
  let left := live_rows_poly.comp ((fst S Q).prod (snd S Q).fst')
  exact flatMapWithInput (f := fun (t : Task) p => joinsWith t.1 t.2 p (liveRows t.1 t.2.2))
    left (joinsWith_poly.comp ((id' (encIn := encPair W R)).prod right))

attribute [local irreducible] ComputableInPolyTime encPair encList interacts in
theorem boundary_poly :
    ComputableInPolyTime (fun p : Task × List Vertex => boundary p.1.1 p.1.2 p.2)
      (encPair W Vs) Vs := by
  let ctx := fst (encPair W Vs) V
  let task := ctx.fst'
  let new := snd (encPair W Vs) V
  let a := interacts_poly.comp (task.fst'.prod (task.snd'.fst'.prod new))
  let b := interacts_poly.comp (task.fst'.prod (task.snd'.snd'.prod new))
  exact filterWithInput (test := fun (p : Task × List Vertex) v => interacts p.1.1 p.1.2.1 v ||
    interacts p.1.1 p.1.2.2 v) (snd W Vs) (bool_or' a b)

attribute [local irreducible] ComputableInPolyTime encPair encList outside boundary joints in
theorem read_poly : ComputableInPolyTime read W F := by
  let src := fst W Vs
  let ext := snd W Vs
  let work := ext.prod ((joints_poly.comp src).prod boundary_poly)
  exact work.comp ((id' (encIn := W)).prod outside_poly)

attribute [local irreducible] ComputableInPolyTime encPair encList allowed in
theorem family_poly :
    ComputableInPolyTime (fun p : Board × List Vertex => family p.1 p.2) (encPair S Vs) Es := by
  let src := fst (encPair S Vs) E
  let e := snd (encPair S Vs) E
  exact filterWithInput (test := fun (p : Board × List Vertex) e => allowed p.1 e e)
    (endpoints_poly.comp (snd S Vs)) (allowed_poly.comp (src.fst'.prod (e.prod e)))

attribute [local irreducible] ComputableInPolyTime encPair encList allowed in
theorem supports_poly : ComputableInPolyTime
    (fun p : Task × Joint × Endpoint => supports p.1 p.2.1 p.2.2) (encPair W (encPair J E)) B := by
  let task := fst W (encPair J E)
  let rest := snd W (encPair J E)
  let a := task.snd'.fst'.fst'.prod rest.fst'.fst'
  let b := task.snd'.snd'.fst'.prod rest.fst'.snd'
  let x := allowed_poly.comp (task.fst'.prod (a.prod rest.snd'))
  let y := allowed_poly.comp (task.fst'.prod (b.prod rest.snd'))
  exact bool_and' x y

attribute [local irreducible] ComputableInPolyTime encPair encList supports family in
theorem witnessed_poly :
    ComputableInPolyTime (fun p : Task × Frame => witnessed p.1 p.2) WF B := by
  let frame := snd W F
  let task := fst W F
  let near := frame.snd'.snd'
  let limited := unary_le' ((length_list V).comp near) (const 2)
  let viewers := family_poly.comp (task.fst'.prod near)
  let report := (PairCompatibility.Helly.scan_poly (test := supports) supports_poly).comp
    (task.prod (frame.snd'.fst'.prod viewers))
  exact bool_or' limited report

private abbrev GateData := encPair W (encPair Js Ns)
private abbrev GateQuery := encPair GateData P

attribute [local irreducible] ComputableInPolyTime encPair encList supports in
theorem keep_poly :
    ComputableInPolyTime (fun p : (Task × List Joint × List Nat) × Pair => keep p.1.1 p.1.2.1 p.1.2.2 p.2)
      GateQuery B := by
  let src := fst GateData P
  let ctx := src.snd'.snd'
  let pair := snd GateData P
  let need := bool_and' (contains ctx pair.fst'.fst') (contains ctx pair.snd'.fst')
  let input := fst GateQuery J
  let task := input.fst'.fst'
  let data := input.snd'
  let chosen := snd GateQuery J
  let left := supports_poly.comp (task.prod (chosen.prod data.fst'))
  let right := supports_poly.comp (task.prod (chosen.prod data.snd'))
  let any := anyWithInput (test := fun (p : (Task × List Joint × List Nat) × Pair) j =>
    supports p.1.1 j p.2.1 && supports p.1.1 j p.2.2) src.snd'.fst' (bool_and' left right)
  exact (need.ite any (const true)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList keep in
theorem project_poly :
    ComputableInPolyTime (fun p : Task × Frame => project p.1 p.2) WF S := by
  let ctx := fst WF P
  let active := (map (fst N D)).comp ctx.snd'.fst'
  let near := (map (fst N D)).comp ctx.snd'.snd'.snd'
  let support := ctx.fst'.prod (ctx.snd'.snd'.fst'.prod near)
  let edge := snd WF P
  let endpointsLive := bool_and' (contains active edge.fst'.fst') (contains active edge.snd'.fst')
  let filterEdges := filterWithInput (test := fun (p : Task × Frame) e =>
    (p.2.1.map Prod.fst).contains e.1.1 && (p.2.1.map Prod.fst).contains e.2.1 &&
      keep p.1 p.2.2.1 (p.2.2.2.map Prod.fst) e) (fst W F).fst'.snd'
    (bool_and' endpointsLive (keep_poly.comp (support.prod edge)))
  exact (snd W F).fst'.prod filterEdges

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem deadEnd_poly : ComputableInPolyTime deadEnd W S := by
  let src := (fst W V).snd'.fst'.fst'
  let candidate := (snd W V).fst'
  let one := filterWithInput (test := fun (t : Task) v => v.1 == t.2.1.1)
    (fst S Q).fst' (beq candidate src)
  exact one.prod (const [])

attribute [local irreducible] ComputableInPolyTime encPair encList project witnessed deadEnd in
theorem fire_poly :
    ComputableInPolyTime (fun p : Task × Frame => fire p.1 p.2) WF OS := by
  let nil := (listIsEmpty' J).comp (snd W F).snd'.fst'
  let rejected := (optionSome S).comp (deadEnd_poly.comp (fst W F))
  let projected := (optionSome S).comp project_poly
  exact (nil.ite rejected (witnessed_poly.ite projected (const none))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList read fire in
theorem gate_poly : ComputableInPolyTime gate W OS := by
  let both := snd S Q
  let unequal := beq both.fst'.fst' both.snd'.fst'
  exact (unequal.ite (const none) (fire_poly.comp ((id' (encIn := W)).prod read_poly))).of_enc_eq
    (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList gate in
theorem scan_poly : ComputableInPolyTime scan S OS := by
  let p := fst (encPair S V) V
  let query := p.fst'.prod (p.snd'.prod (snd (encPair S V) V))
  have scanOne : ComputableInPolyTime (fun p : Board × Vertex => p.1.1.findSome? (fun b => gate (p.1,(p.2,b))))
      (encPair S V) OS := findSome_poly (fst S V).fst' (gate_poly.comp query)
  exact findSome_poly (fst Vs Ps) scanOne

theorem step_poly : ComputableInPolyTime step S OS := by
  let next := optionElimWithInput (body := fun (_ : Board) out => some out) PairCompatibility.Helly.step_poly
    scan_poly ((optionSome S).comp (snd S S))
  apply next.of_enc_eq
  intro s
  change OS (step s) = OS ((PairCompatibility.Helly.step s).elim (scan s) some)
  cases h : PairCompatibility.Helly.step s <;> simp [step,h]

theorem close_poly : ComputableInPolyTime close S S :=
  PairCompatibility.closeWith_poly step_poly step_sublist

theorem fromBoard_poly : ComputableInPolyTime fromBoard S Answer :=
  orElse_poly (inspect_poly.comp close_poly) PairCompatibility.Helly.from_board_poly

attribute [local irreducible] ComputableInPolyTime encPair encList checkPins fromBoard prepare in
theorem decide_domains_poly :
    ComputableInPolyTime (fun p : Oracle × Domains => decideDomains p.1 p.2) (encPair O Ds) Answer := by
  let live := ReportElimination.check_poly.comp ((fst O Ds).prod (const []))
  exact (live.ite (fromBoard_poly.comp prepare_poly) (const (some false))).of_enc_eq (fun _ => rfl)

def attempt (f : CNF Nat) : Option Bool :=
  let o := build (OneMiddle.binaryPart f)
  decideDomains o (ChoiceFusion.singletonMenus (ChoiceDominance.close o (OneMiddle.widePart f)))

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  have bin := OneMiddle.binaryPart_width f
  exact ((decide_domains_exact hit).trans (ChoiceFusion.singletonMenus_exact bin)).trans
    ((ChoiceDominance.close_exact bin).trans (exists_congr (OneMiddle.partition_exact f)))

attribute [local irreducible] ComputableInPolyTime encList encPair decideDomains ChoiceDominance.close ChoiceFusion.singletonMenus in
theorem attempt_poly : ComputableInPolyTime attempt (encList R) Answer := by
  let C := encList R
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
      (fun p : Oracle × CNF Nat => decideDomains p.1 (ChoiceFusion.singletonMenus (ChoiceDominance.close p.1 p.2)))
      (encPair O C) Answer := decide_domains_poly.comp ((fst O C).prod payload)
  exact closeOut.comp setup

def solveCNF (width localCap cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt f).orElse fun _ => ChoiceFusion.solveCNF width localCap cap fallback f

theorem solveCNF_exact {width localCap cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF width localCap cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt f with
  | none => exact ChoiceFusion.solveCNF_exact (by simpa [solveCNF,h] using hit)
  | some a =>
    have eq : a = b := by simpa [solveCNF,h] using hit
    exact eq ▸ attempt_exact h

attribute [local irreducible] attempt ChoiceFusion.solveCNF in
theorem solveCNF_poly (width localCap cap fallback : Nat) :
    ComputableInPolyTime (solveCNF width localCap cap fallback) (encList R) Answer :=
  orElse_poly attempt_poly (ChoiceFusion.solveCNF_poly width localCap cap fallback)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoicePairProjection
