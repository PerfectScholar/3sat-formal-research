import ResidualSeedAutarkyCompactGuardedRegionsQuery
import ResidualSeedAutarkyCompactGuardedPortTableNative
import ResidualSeedAutarkyCompactBitPivotRegionsNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConditionalHornPairs.Regional (Names Parts)
open Paired.RegionalProjection (Prepared encRegionalPlan projectedPhases phases_poly)
open Paired.RegionalProjection.Release (assemble_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary boundary_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions_poly -> sourceRegions_poly

set_option maxRecDepth 25000
set_option maxHeartbeats 8500000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev M := encPair (encPair Ns Ns) (encPair Cs Cs)
private abbrev Ms := encList M
private abbrev P := encPair C C
private abbrev Z := encPair Ns encRegionalPlan
private abbrev Zs := encList Z
private abbrev V := encPair C Zs
abbrev encViews := encList V
private abbrev O := GuardImplicationTable.encOracle
private abbrev E := encPair C O
private abbrev T := encPair (encPair E Ms) L

theorem collectAll_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime collectAll (encList (encOption enc)) (encOption (encList enc)) := by
  let opt := encOption enc
  let xs := encList opt
  have good := allWithInput (test := fun (_ : List (Option α)) entry => entry.isSome)
    (id' (encIn := xs)) (optionIsSome (snd xs opt))
  have keep := CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
    (model := fun (_ : List (Option α)) entry => entry) (id' (encIn := xs)) (snd xs opt)
  unfold collectAll
  exact good.ite ((optionSome (encList enc)).comp keep) (const none)

private theorem cacheAt_poly :
    ComputableInPolyTime (fun p : Parts × Names => cacheAt p.1 p.2) (encPair P Ns) (encOption M) := by
  let s := encPair P Ns
  let b := snd P Ns
  let part := fst P Ns
  let vars := (CNF.computableInPolyTime_distinctVars N).comp part.fst'
  let ports := boundary_poly.comp (vars.prod b)
  let body := TwoTerminal.localRows_poly.comp (part.snd'.prod b)
  let planned := BitPivot.plan_poly.comp body
  let x := fst s Cs
  let bs := snd s Cs
  let atPorts := ports.comp x
  let messages := phases_poly.comp (bs.prod atPorts)
  unfold cacheAt
  exact optionMapWithInput (f := fun p bs =>
    ((p.2,boundary p.1.1.distinctVars p.2),
     (bs,projectedPhases bs (boundary p.1.1.distinctVars p.2))))
    planned (((b.comp x).prod atPorts).prod (bs.prod messages))

theorem cache_poly : ComputableInPolyTime cache P (encOption Ms) := by
  unfold cache
  exact (collectAll_poly M).comp (mapWithInput (f := cacheAt) (sourceRegions_poly.comp (snd C C)) cacheAt_poly)

theorem consequences_poly :
    ComputableInPolyTime (fun p : Base × Literal Nat => consequences p.1 p.2) (encPair E L) R := by
  let s := encPair E L
  let x := fst s L
  let y := snd s L
  let test := GuardImplicationTable.precedes_poly.comp (x.fst'.snd'.prod (x.snd'.prod y))
  unfold consequences
  exact filterWithInput (test := fun (p : Base × Literal Nat) r => GuardImplicationTable.precedes p.1.2 p.2 r)
    (GuardImplicationTable.vertices_poly.comp (fst E L).fst') test

private theorem restricted_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Names) × List (CNF Nat) => restricted p.1.1 p.1.2 p.2)
      (encPair (encPair R Ns) Cs) Cs := by
  let s := encPair R Ns
  let d := encPair s Cs
  let guard := filterWithInput (test := fun (p : Clause Nat × Names) l => p.2.contains l.1)
    (fst R Ns) (contains (fst s L).snd' (snd s L).fst')
  let current := fst d C
  let recipe := guard.comp current.fst'
  unfold restricted
  exact mapWithInput (f := fun (p : (Clause Nat × Names) × List (CNF Nat)) h =>
    GuardAnchorChain.condition (h,p.1.1.filter fun l => p.1.2.contains l.1)) (snd s Cs)
    (GuardAnchorChain.condition_poly.comp ((snd d C).prod recipe))

private theorem summarize_poly :
    ComputableInPolyTime (fun p : Clause Nat × Menu => summarize p.1 p.2) (encPair R M) (encOption C) := by
  let pins := fst R M
  let data := snd R M
  let scope := pins.prod data.fst'.snd'
  let free := PortTable.free_poly.comp scope
  let count := unary_le' ((length_list N).comp free) (const 2)
  let fast := (optionSome C).comp (PortTable.build_poly.comp (scope.prod data.snd'.fst'))
  let slow := JointPhaseHull.checked_poly.comp (restricted_poly.comp (scope.prod data.snd'.snd'))
  refine (count.ite fast slow).of_enc_eq ?_
  intro p
  by_cases small : (PortTable.free p.1 p.2.1.2).length ≤ 2 <;> simp [summarize,small]

private theorem zone_poly :
    ComputableInPolyTime (fun p : Clause Nat × Menu => zone p.1 p.2) (encPair R M) (encOption Z) := by
  let d := encPair R M
  let x := fst d C
  let result := x.snd'.fst'.fst'.prod ((snd d C).prod x.snd'.snd'.fst')
  unfold zone
  exact optionMapWithInput (f := fun (p : Clause Nat × Menu) f => (p.2.1.1,(f,p.2.2.1))) summarize_poly result

theorem branch_poly :
    ComputableInPolyTime (fun p : (Base × List Menu) × Literal Nat => branch p.1.1 p.1.2 p.2)
      T (encOption encViews) := by
  let s := fst (encPair E Ms) L
  let pin := snd (encPair E Ms) L
  let t := encPair T M
  have negate : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  have dead := GuardImplicationTable.precedes_poly.comp
    (s.fst'.snd'.prod (pin.prod (negate.comp pin)))
  have implied := consequences_poly.comp (s.fst'.prod pin)
  let ready := mapWithInput (f := fun (p : (Base × List Menu) × Literal Nat) m =>
    zone (consequences p.1.1 p.2) m) s.snd' (zone_poly.comp ((implied.comp (fst T M)).prod (snd T M)))
  have packed := (collectAll_poly Z).comp ready
  let f := fst T Zs
  let zs := snd T Zs
  let one := (cons' pin (const (encOut := R) []))
  let extra := cons' one (const (encOut := C) [])
  let base := (listAppend' s.fst'.fst' extra).comp f
  let compiled := (assemble_poly.comp (base.prod zs)).prod zs
  let complete := optionMapWithInput (f := fun (p : (Base × List Menu) × Literal Nat) zs =>
    [(Paired.RegionalProjection.Release.assemble (p.1.1.1 ++ [[p.2]]) zs,zs)]) packed
    (cons' compiled (const []))
  unfold branch
  exact dead.ite (const (some [])) complete

theorem both_poly :
    ComputableInPolyTime (fun p : (Base × List Menu) × Nat => both p.1.1 p.1.2 p.2)
      (encPair (encPair E Ms) N) (encOption encViews) := by
  let ctx := encPair E Ms
  let d := encPair ctx N
  let name := snd ctx N
  let base := fst ctx N
  let run (b : Bool) := branch_poly.comp (base.prod (name.prod (const (encOut := B) b)))
  let x := fst d encViews
  let hi := (run true).comp x
  let work := optionMapWithInput (f := fun (p : ((Base × List Menu) × Nat) × List Prepared) hi => p.2 ++ hi) hi
    (listAppend' (fst (encPair d encViews) encViews).snd' (snd (encPair d encViews) encViews))
  refine (optionElimWithInput (body := fun (p : (Base × List Menu) × Nat) lo =>
    (branch p.1.1 p.1.2 (p.2,true)).map (lo ++ ·)) (run false) (const none) work).of_enc_eq ?_
  intro p
  cases ready : branch p.1.1 p.1.2 (p.2,false) <;> simp [both,ready]

theorem attempt_poly : ComputableInPolyTime attempt P (encOption encViews) := by
  let base := fst C C
  let frame := base.prod (GuardImplicationTable.build_poly.comp base)
  let input := encPair P Ms
  let shared := encPair (encPair E Ms) Ns
  let pick := fst shared N
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst P Ms).fst'
  let once := ((frame.comp (fst P Ms)).prod (snd P Ms)).prod names
  have search := (findSome_poly (offer := fun (p : (Base × List Menu) × Names) n =>
    both p.1.1 p.1.2 n) (snd (encPair E Ms) Ns)
    (both_poly.comp (pick.fst'.prod (snd shared N)))).comp once
  refine (optionElimWithInput (body := fun (p : Parts) ms =>
    p.1.distinctVars.findSome? (both (p.1,GuardImplicationTable.build p.1) ms))
    cache_poly (const none) search).of_enc_eq ?_
  intro p
  cases chosen : GuardedRegions.cache p <;> simp [attempt,chosen]

#print axioms cache_poly
#print axioms consequences_poly
#print axioms branch_poly
#print axioms both_poly
#print axioms attempt_poly

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions
