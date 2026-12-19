import ResidualSeedAutarkyCompactSeparatorViews
import ResidualBinaryTorsoArticulationNative
import ResidualSeedAutarkyCompactGuardedRegionsNative

namespace CanonicalResidual.SeedAutarky.Compact.SeparatorProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Articulation (Query guard_poly regions_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open ConditionalHornPairs.Regional (partition_poly)
open Paired.RegionalProjection (buildBank_poly live live_poly)

set_option maxRecDepth 23000
set_option maxHeartbeats 7600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev Q := encPair C N
private abbrev A := encPair Ns C
private abbrev As := encList A
private abbrev Y := encPair N (encPair C As)
private abbrev W := GuardedRegions.encViews
private abbrev O := GuardImplicationTable.encOracle
private abbrev J := encPair Ns (encList O)
private abbrev T := encPair O (encList J)
private abbrev Ts := encList T
private abbrev P := encPair Ns Ts
private abbrev Ps := encList P
private abbrev V := encPair B Ps
abbrev encRoute := encPair N (encPair V V)

theorem leaf_poly : ComputableInPolyTime leaf C (encOption W) := by
  have width : ComputableInPolyTime Paired.CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  have narrow : ComputableInPolyTime (fun f : CNF Nat => f.all (fun r => decide (r.length ≤ 2))) C B :=
    computableInPolyTime_all_length_le 2
  have direct := (optionSome W).comp (cons' ((id' (encIn := C)).prod
    (const (encOut := encList (encPair Ns Paired.RegionalProjection.encRegionalPlan)) [])) (const []))
  have guarded := GuardedRegions.attempt_poly.comp partition_poly
  unfold leaf
  exact width.ite (narrow.ite direct guarded) (const none)

theorem layout_poly : ComputableInPolyTime layout Q Y := by
  let p := encPair Q Ns
  let scan := TwoTerminal.localRows_poly.comp ((fst Q Ns).fst'.prod (snd Q Ns))
  let each := (snd Q Ns).prod scan
  have arms := mapWithInput (f := fun (q : Query) s => (s,TwoTerminal.localRows q.1 s))
    regions_poly each
  unfold layout
  exact (snd C N).prod (guard_poly.prod arms)

private theorem panel_poly (b : Bool) :
    ComputableInPolyTime (fun p : Nat × Arm => panel p.1 b p.2) (encPair N A) (encOption P) := by
  let d := encPair N A
  let pin := (fst N A).prod (const (encOut := B) b)
  let reduced := TwoTerminal.restrict_poly.comp (((snd N A).snd').prod pin)
  let ready := leaf_poly.comp reduced
  let p := fst d W
  let frames := (map buildBank_poly).comp (snd d W)
  unfold panel
  exact optionMapWithInput (f := fun p qs => (p.2.1,qs.map Paired.RegionalProjection.buildBank))
    ready (p.snd'.fst'.prod frames)

private theorem tests_poly : ComputableInPolyTime (fun p : Panel × Nat => tests p.1 p.2) (encPair P N) B := by
  let d := encPair P N
  let t := snd d T
  let name := (fst d T).snd'
  unfold tests
  exact anyWithInput (test := fun (p : Panel × Nat) t => live t p.2) (fst P N).snd' (live_poly.comp (t.prod name))

private theorem read_poly : ComputableInPolyTime (fun p : Panel × Nat => read p.1 p.2) (encPair P N) B := by
  let owned := contains (fst P N).fst' (snd P N)
  unfold read
  exact owned.ite tests_poly (const true)

private theorem guardEval_poly (bit : Bool) :
    ComputableInPolyTime (fun f : CNF Nat => f.eval (fun _ => bit)) C B :=
  CNF.computableInPolyTime_eval (id' (encIn := C)) (const bit (encOut := B))

theorem branch_poly (b : Bool) : ComputableInPolyTime (branch · b) Y (encOption V) := by
  let p := encPair Y A
  let d := fst Y A
  let arm := snd Y A
  let inspect := (panel_poly b).comp (d.fst'.prod arm)
  have reports := mapWithInput (f := fun (l : Layout) a => panel l.1 b a) (snd N (encPair C As)).snd' inspect
  have accepted := (GuardedRegions.collectAll_poly P).comp reports
  let r := encPair Y Ps
  let entry := snd r P
  let v := (fst r P).fst'.fst'
  have sat := allWithInput (test := fun (p : Layout × List Panel) a => tests a p.1.1)
    (snd Y Ps) (tests_poly.comp (entry.prod v))
  have result := optionMapWithInput (f := fun (l : Layout) ps => (ps.all (tests · l.1),ps))
    accepted (sat.prod (snd Y Ps))
  unfold branch
  exact ((guardEval_poly b).comp (snd N (encPair C As)).fst').ite result (const (some (false,[])))

theorem both_poly : ComputableInPolyTime both Y (encOption encRoute) := by
  let d := encPair Y V
  let x := fst Y V
  let lo := snd Y V
  let arg := fst d V
  have chosen := optionMapWithInput (f := fun (p : Layout × Side) hi => (p.1.1,p.2,hi))
    ((branch_poly true).comp x) (arg.fst'.fst'.prod (arg.snd'.prod (snd d V)))
  let check := unary_le' (const 2) ((length_list A).comp (snd N (encPair C As)).snd')
  have pair := optionElimWithInput (body := fun (l : Layout) lo =>
      (branch l true).map fun hi => (l.1,lo,hi)) (branch_poly false) (const none) chosen
  refine (check.ite pair (const none)).of_enc_eq ?_
  intro l
  by_cases h : 2 ≤ l.2.2.length
  · cases found : branch l false <;> simp [both,h,found]
  · simp [both,h]

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encRoute) := by
  unfold attempt
  exact findSome_poly (offer := fun (f : CNF Nat) v => both (layout (f,v)))
    (CNF.computableInPolyTime_distinctVars N) (both_poly.comp layout_poly)

private theorem reachSide_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Nat × Side) × Nat => reachSide p.1.1 b p.1.2 p.2)
      (encPair (encPair N V) N) B := by
  let c := encPair N V
  let d := encPair c N
  let s := fst c N
  let name := snd c N
  let branch := s.snd'
  let eq := beq name s.fst'
  let p := fst d P
  let item := snd d P
  have all := allWithInput (test := fun (p : (Nat × Side) × Nat) a => read a p.2)
    branch.snd' (read_poly.comp (item.prod p.snd'))
  unfold reachSide
  exact bool_and' branch.fst' (eq.ite (const b) all)

theorem reach_poly :
    ComputableInPolyTime (fun p : Route × Nat => reach p.1 p.2) (encPair encRoute N) B := by
  let root := fst encRoute N
  let name := snd encRoute N
  let one (b : Bool) (side : ComputableInPolyTime (fun r : Route × Nat => if b then r.1.2.2 else r.1.2.1)
      (encPair encRoute N) V) := (reachSide_poly b).comp ((root.fst'.prod side).prod name)
  unfold reach
  exact bool_or' (one false root.snd'.fst') (one true root.snd'.snd')

#print axioms leaf_poly
#print axioms layout_poly
#print axioms branch_poly
#print axioms both_poly
#print axioms attempt_poly
#print axioms reach_poly

end CanonicalResidual.SeedAutarky.Compact.SeparatorProjection
