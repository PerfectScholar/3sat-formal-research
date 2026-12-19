import ResidualSeedAutarkyCompactBoundaryReplay
import ResidualSeedAutarkyCompactSymbolicBoundaryNative
import ResidualSeedAutarkyCompactRegionalBankNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows_poly)
open Symbolic (Entry)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open Paired.RegionalProjection (Zone encRegionalPlan fromSlices buildBank_poly live_poly)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime region slices summary uniform splitAt
attribute [local irreducible] Symbolic.scope Symbolic.packet Symbolic.region Symbolic.repeated
attribute [local irreducible] Paired.CoverSearch.plan fromSlices Paired.RegionalProjection.buildBank
attribute [local irreducible] Paired.RegionalProjection.live GuardImplicationTable.build

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C Ns
private abbrev O := GuardImplicationTable.encOracle
private abbrev BankCode := encPair O (encList (encPair Ns (encList O)))
private abbrev K := encPair N C
private abbrev Ks := encList K
private abbrev Z := encPair Ns encRegionalPlan
private abbrev Zs := encList Z
private abbrev P := encPair C (encPair Zs Ks)
private abbrev Ps := encList P
abbrev encRoute := encPair C (encPair BankCode Ks)

private theorem pin_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => pin p.1 p.2 b) (encPair C N) C := by
  let literal := (snd C N).prod (const (encOut := B) b)
  let pinned := TwoTerminal.restrict_poly.comp ((fst C N).prod literal)
  unfold pin
  exact cons' (cons' literal (const (encOut := R) [])) pinned

private theorem pair_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => pair p.1 p.2) (encPair C N) Cs :=
  cons' (pin_poly false) (cons' (pin_poly true) (const []))

private theorem splitAt_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => splitAt p.1 p.2) (encPair C N) (encOption Cs) := by
  let width : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  let all := allWithInput (test := fun (_ : List (CNF Nat)) f => ClauseMinimum.narrow f)
    (id' (encIn := Cs)) (width.comp (snd Cs C))
  unfold splitAt
  exact ((all.ite (optionSome Cs) (const none)).comp pair_poly)

theorem slices_poly : ComputableInPolyTime slices C (encOption Cs) := by
  let width : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  let tried := findSome_poly (offer := splitAt) (CNF.computableInPolyTime_distinctVars N) splitAt_poly
  let paired := Paired.CoverSearch.plan_poly 1
  let fall := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    tried paired ((optionSome Cs).comp (snd C Cs))
  let direct := (optionSome Cs).comp (cons' (id' (encIn := C)) (const []))
  refine (width.ite direct fall).of_enc_eq ?_
  intro f
  unfold slices
  by_cases narrow : ClauseMinimum.narrow f = true
  · simp [narrow]
  · cases h : f.distinctVars.findSome? (splitAt f) <;> simp [narrow]

private theorem interiorRows_poly :
    ComputableInPolyTime (fun p : Query => interiorRows p.1 p.2) Q C := by
  let d := encPair Q R
  let ctx := fst d L
  let lit := snd d L
  let row := filterWithInput (test := fun (p : Query × Clause Nat) l => !p.1.2.contains l.1)
    (snd Q R) (bool_not.comp (contains ctx.fst'.snd' lit.fst'))
  unfold interiorRows
  exact mapWithInput (f := fun (p : Query) r => r.filter fun l => !p.2.contains l.1) (fst C Ns) row

private theorem uniform_poly : ComputableInPolyTime (fun p : Query => uniform p.1 p.2) Q B := by
  unfold uniform
  exact ImplicationCover.check_poly.comp ((GuardImplicationTable.build_poly.comp interiorRows_poly).prod
    (const (encOut := R) []))

theorem summary_poly :
    ComputableInPolyTime (fun p : Query × List (CNF Nat) => summary p.1.1 p.1.2 p.2)
      (encPair Q Cs) (encOption C) := by
  let d := encPair Q Cs
  let h := fst Q Cs
  let b := snd Q Cs
  let row := snd d C
  let settings := fst d C
  let direct := anyWithInput (test := fun (p : Query × List (CNF Nat)) b => uniform b p.1.2)
    b (uniform_poly.comp (row.prod settings.fst'.snd'))
  let search := Paired.RegionalProjection.fromSlices_poly.comp (b.prod (Symbolic.scope_poly.comp h))
  have available : ComputableInPolyTime (fun p : (Query × List (CNF Nat)) × Paired.RegionalProjection.RegionalPlan =>
      some p.2.1) (encPair d encRegionalPlan) (encOption C) :=
    (optionSome C).comp (snd d encRegionalPlan).fst'
  let use := optionElimWithInput
    (body := fun (_ : Query × List (CNF Nat)) (selected : Paired.RegionalProjection.RegionalPlan) => some selected.1)
    search (Symbolic.packet_poly.comp h) available
  refine (direct.ite (const (some [])) use).of_enc_eq ?_
  intro p
  unfold summary
  by_cases h : (p.2.any fun b => uniform b p.1.2) = true
  · simp [h]
  · cases checked : fromSlices p.2 (Symbolic.scope p.1.1 p.1.2) <;> simp [h,checked]

private theorem region_poly :
    ComputableInPolyTime (fun p : Query × Names => region p.1 p.2) (encPair Q Ns) (encOption P) := by
  let d := encPair Q Ns
  let q := fst Q Ns
  let s := snd Q Ns
  let f := localRows_poly.comp (q.fst'.prod s)
  let picked := slices_poly.comp f
  let localConfig := encPair d Cs
  let query := fst d Cs
  let bs := snd d Cs
  let found := summary_poly.comp (((f.comp query).prod query.fst'.snd').prod bs)
  let supplied := fst localConfig C
  let base := snd localConfig C
  let one := (supplied.fst'.snd').prod (base.prod supplied.snd')
  let zs := cons' one (const (encOut := Zs) [])
  let segmented := optionMapWithInput
    (f := fun (p : (Query × Names) × List (CNF Nat)) g => (g,[(p.1.2,g,p.2)],[]))
    found (base.prod (zs.prod (const (encOut := Ks) [])))
  let legacy := encPair C Ks
  let b := snd d legacy
  let old := optionMapWithInput (f := fun (_ : Query × Names) b => (b.1,[],b.2))
    Symbolic.region_poly (b.fst'.prod ((const (encOut := Zs) []).prod b.snd'))
  refine (optionElimWithInput
    (body := fun (p : Query × Names) bs =>
      (summary (TwoTerminal.localRows p.1.1 p.2) p.1.2 bs).map fun g => (g,[(p.2,g,bs)],[]))
    picked old segmented).of_enc_eq ?_
  intro p
  unfold region
  cases h : slices (TwoTerminal.localRows p.1.1 p.2) <;>
    simp only [Function.comp_apply,h,Option.elim_none,Option.elim_some]

private theorem assembled_poly :
    ComputableInPolyTime (fun p : Query × List Region => assembled p.1 p.2) (encPair Q Ps) encRoute := by
  let region_ := snd (encPair Q Ps) P
  let list_ := snd Q Ps
  let zs := flatMapWithInput (f := fun (_ : Query × List Region) r => r.2.1) list_ region_.snd'.fst'
  let es := flatMapWithInput (f := fun (_ : Query × List Region) r => r.2.2) list_ region_.snd'.snd'
  let append := flatMapWithInput (f := fun (_ : Query × List Region) r => r.1) list_ region_.fst'
  let base := listAppend' (PairCut.guard_poly.comp (fst Q Ps)) append
  let bank := buildBank_poly.comp (base.prod zs)
  unfold assembled core zones entries
  exact base.prod (bank.prod es)

theorem compile_poly : ComputableInPolyTime compile Q (encOption encRoute) := by
  let topology := discover_poly.comp PairCut.cutQuery_poly
  let records := mapWithInput (f := region) topology region_poly
  let packed := (GuardedRegions.collectAll_poly P).comp records
  let accepted := optionMapWithInput (f := assembled) packed assembled_poly
  let width : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  unfold compile
  exact (width.comp PairCut.guard_poly).ite accepted (const none)

theorem reach_poly :
    ComputableInPolyTime (fun p : Route × Nat => reach p.1 p.2) (encPair encRoute N) B := by
  let d := encPair encRoute N
  let p := fst encRoute N
  let v := snd encRoute N
  let request := fst d K
  let entry := snd d K
  let matched := beq entry.fst' request.snd'
  let chosen := findWithInput (test := fun (p : Route × Nat) e => e.1 == p.2) p.snd'.snd' matched
  let expanded := listAppend' request.fst'.fst' entry.snd'
  have test : ComputableInPolyTime (fun p : (Route × Nat) × Entry =>
      CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared.check
        (GuardImplicationTable.build (p.1.1.1 ++ p.2.2)) [])
      (encPair d K) B := ImplicationCover.check_poly.comp
    ((GuardImplicationTable.build_poly.comp expanded).prod (const (encOut := R) []))
  let fallback := live_poly.comp (p.snd'.fst'.prod v)
  refine (optionElimWithInput (body := fun (p : Route × Nat) e =>
    CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared.check
      (GuardImplicationTable.build (p.1.1 ++ e.2)) [])
    chosen fallback test).of_enc_eq ?_
  intro p
  unfold reach lookup
  cases h : p.1.2.2.find? (fun e => e.1 == p.2) <;> rfl

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encRoute) :=
  compile_poly.comp ((id' (encIn := C)).prod Symbolic.repeated_poly)

#print axioms slices_poly
#print axioms summary_poly
#print axioms compile_poly
#print axioms reach_poly
#print axioms attempt_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay
