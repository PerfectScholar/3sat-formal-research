import ResidualCommonBoundaryUnitRouting
import ResidualPrivateLinkCommonBoundaryNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle build_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ProjectedPins.Shared (compatible compatible_poly)

set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Ns := encList N
private abbrev O := encOracle
private abbrev S := encPair O R
private abbrev W := encPair O Ns
private abbrev U := encPair C Ns
private abbrev J := encPair O (encPair L L)

theorem literals_poly : ComputableInPolyTime (BinaryCoreSummary.literals (V := Nat)) Ns R := by
  let n := snd Ns N
  let low := n.prod (const (encOut := B) false)
  let high := n.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (cons' low (cons' high (const [])))

private theorem self_poly :
    ComputableInPolyTime (fun q : (Oracle × List Nat) × Lit => compatible q.1.1 q.2 q.2)
      (encPair W L) B := by
  let lit := snd W L
  exact compatible_poly.comp ((fst W L).fst'.prod (lit.prod lit))

private theorem live_poly : ComputableInPolyTime (fun p : Oracle × List Nat => live p.1 p.2) W R :=
  filterWithInput (literals_poly.comp (snd O Ns)) self_poly

private theorem pairOK_poly : ComputableInPolyTime (fun p : Oracle × (Lit × Lit) => pairOK p.1 p.2.1 p.2.2) J B := by
  let lr := snd O (encPair L L)
  exact bool_or' (beq lr.fst'.fst' lr.snd'.fst') compatible_poly

private theorem freeMixing_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => freeMixing p.1 p.2) S B := by
  let V := encPair S L
  let data := (fst V L).fst'
  let left := (fst V L).snd'
  let test := pairOK_poly.comp (data.fst'.prod (left.prod (snd V L)))
  let once := allWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) r => pairOK p.1.1 p.2 r)
    (fst S L).snd' test
  exact allWithInput (test := fun (p : Oracle × Clause Nat) l => p.2.all (pairOK p.1 l))
    (snd O R) once

theorem test_poly : ComputableInPolyTime (fun p : Oracle × List Nat => test p.1 p.2) W B := by
  let indep := freeMixing_poly.comp ((fst O Ns).prod live_poly)
  exact bool_or' (fst O Ns).fst' indep

theorem units_poly : ComputableInPolyTime (fun p : Oracle × List Nat => units p.1 p.2) W C := by
  let blocked := filterWithInput (test := fun (p : Oracle × List Nat) l => !compatible p.1 l l)
    (literals_poly.comp (snd O Ns)) (bool_not.comp self_poly)
  let flip := (fst N B).prod (bool_not.comp (snd N B))
  let single := cons' flip (const (encOut := R) [])
  exact (fst O Ns).fst'.ite (const [[]]) ((map single).comp blocked)

attribute [local irreducible] GuardImplicationTable.build test units in
theorem run_poly : ComputableInPolyTime run U (encOption C) := by
  let data := (build_poly.comp (fst C Ns)).prod (snd C Ns)
  let yes := (optionSome C).comp units_poly
  exact ((test_poly.ite yes (const none)).comp data).of_enc_eq (fun q => by unfold run; rfl)

#print axioms test_poly
#print axioms run_poly

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitProjection

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitRouting

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback

set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encPair L L
private abbrev P := encPair C K
private abbrev Q := encPair P C
private abbrev Ns := encList N
private abbrev U := encOption C
private abbrev O := encOption B

theorem tails_poly : ComputableInPolyTime tails P C := by
  let input := fst P R
  let rm := remove_poly.comp (input.snd'.prod (snd P R))
  exact mapWithInput (f := fun (p : Job) r => remove p.2 r) group_poly rm

theorem rest_poly : ComputableInPolyTime rest P C := others_poly

private theorem shared_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => GuardPrivate.shared p.1 p.2)
    (encPair C C) Ns := by
  let names := CNF.computableInPolyTime_distinctVars N
  let both := (names.comp (fst C C)).prod (names.comp (snd C C))
  let ctx := fst (encPair Ns Ns) N
  let keep := contains ctx.snd' (snd (encPair Ns Ns) N)
  let select := filterWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v) (fst Ns Ns) keep
  exact select.comp both

theorem surface_poly : ComputableInPolyTime surface P Ns :=
  shared_poly.comp (tails_poly.prod rest_poly)

theorem admitted_poly : ComputableInPolyTime admitted P B := by
  let k := snd C K
  let apart := bool_not.comp (beq k.fst'.fst' k.snd'.fst')
  let has := bool_not.comp ((listIsEmpty' R).comp group_poly)
  let width := unary_le' (length_list L) (const 2)
  let thin := allWithInput (test := fun (_ : Job) (r : Clause Nat) => decide (r.length ≤ 2))
    tails_poly (width.comp (snd P R))
  let names := (CNF.computableInPolyTime_distinctVars N).comp tails_poly
  let noL := bool_not.comp (contains names k.fst'.fst')
  let noR := bool_not.comp (contains names k.snd'.fst')
  exact bool_and' (bool_and' (bool_and' (bool_and' apart has) thin) noL) noR

private theorem result_poly : ComputableInPolyTime (fun p : Job × CNF Nat => result p.1 p.2) Q C := by
  let p := fst P C
  let q := fst Q R
  let prefixRow := pairRow_poly.comp q.fst'.snd'
  let fixed := listAppend' prefixRow (snd Q R)
  let tagged := mapWithInput (f := fun (s : Job × CNF Nat) r => pairRow s.1.2 ++ r) (snd P C) fixed
  exact listAppend' (rest_poly.comp p) tagged

theorem fit_poly : ComputableInPolyTime (fun p : Job × CNF Nat => fit p.1 p.2) Q U := by
  let n := length_list R
  let cap := (n.comp group_poly).comp (fst P C)
  let allowed := unary_le' (n.comp (snd P C)) cap
  exact allowed.ite ((optionSome C).comp result_poly) (const none)

attribute [local irreducible] UnitProjection.run tails surface fit admitted in
theorem plan_poly : ComputableInPolyTime plan P U := by
  let attempt := UnitProjection.run_poly.comp (tails_poly.prod surface_poly)
  let got := optionElimWithInput (body := fun p u => fit p u) attempt (const none) fit_poly
  exact (admitted_poly.ite got (const none)).of_enc_eq (fun p => by
    cases entered : admitted p <;> cases found : UnitProjection.run (tails p,surface p) <;>
      simp [plan,entered,found])

theorem scan_poly : ComputableInPolyTime scan C U :=
  Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (offer := fun f k => plan (f,k)) keys_poly plan_poly

theorem offer_poly : ComputableInPolyTime offer C U :=
  scan_poly.comp CommonBoundary.snapshot_poly.snd'

def attempt (f : CNF Nat) : Option Bool := (offer f).bind ShortResolution.attemptCNF

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,found,h⟩ := Option.bind_eq_some_iff.mp hit
  exact (ShortResolution.attemptCNF_sound h).trans (offer_sat found)

attribute [local irreducible] offer ShortResolution.attemptCNF in
private theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have downstream : ComputableInPolyTime ShortResolution.attemptCNF C O := ShortResolution.attemptCNF_poly
  let checked := optionElimWithInput (body := fun (_ : CNF Nat) g => ShortResolution.attemptCNF g)
    offer_poly (const none) (downstream.comp (snd C C))
  exact checked.of_enc_eq (fun f => by cases found : offer f <;> simp [attempt,found])

def solve (f : CNF Nat) : Option Bool := (CommonBoundary.solve f).orElse (fun _ => attempt f)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : CommonBoundary.solve f = some b) :
    solve f = some b := by simp [solve,old]

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : CommonBoundary.solve f with
  | none => exact attempt_exact (by simpa [solve,old] using hit)
  | some c => exact CommonBoundary.solve_exact (by simpa [solve,old] using hit)

attribute [local irreducible] CommonBoundary.solve attempt in
theorem solve_poly : ComputableInPolyTime solve C O := by
  let machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    CommonBoundary.solve_poly attempt_poly ((optionSome B).comp (snd C B))
  exact machine.of_enc_eq (fun f => by cases h : CommonBoundary.solve f <;> simp [solve,h])

#print axioms plan_poly
#print axioms offer_poly
#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitRouting
