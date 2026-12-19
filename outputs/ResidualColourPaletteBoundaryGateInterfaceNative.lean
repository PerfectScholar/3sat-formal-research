import ResidualColourPaletteBoundaryGateInterface
import ResidualColourPaletteBoundaryGateComponentsNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Interface

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ClosedComponentSqueeze (assignments_poly)
open CanonicalResidual.SameScopeTrim (value_poly)

set_option maxRecDepth 6500
set_option maxHeartbeats 1450000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair (encPair L L) R
private abbrev Ps := encList P
private abbrev I := encPair Ps C
private abbrev S := encList N
private abbrev Ss := encList S
private abbrev W := encList B
private abbrev Reply := encOption B
private abbrev E := encPair R Reply
private abbrev Es := encList E
private abbrev Local := encPair I S
private abbrev Prep := encPair I (encPair C Ss)
private abbrev F := encPair C Es

private theorem routing_poly : ComputableInPolyTime routing I I := by
  have marker : ComputableInPolyTime (fun x : Nat => [(x,true)]) N R := by fun_prop
  have names := (CNF.computableInPolyTime_distinctVars N).comp (snd Ps C)
  exact (fst Ps C).prod ((ComputableInPolyTime.map marker).comp names)

private theorem covers_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => covers p.1 p.2) (encPair S R) B :=
  allWithInput (snd S R) (contains (fst (encPair S R) L).fst' (snd (encPair S R) L).fst')

private theorem internal_poly :
    ComputableInPolyTime (fun p : List Names × Clause Nat => internal p.1 p.2) (encPair Ss R) B := by
  let J := encPair Ss R
  let row := snd Ss R
  let nonempty := bool_not.comp ((listIsEmpty' L).comp row)
  let check := (snd J S).prod (row.comp (fst J S))
  have inside := anyWithInput (test := fun (p : List Names × Clause Nat) s => covers s p.2)
    (fst Ss R) (covers_poly.comp check)
  exact bool_and' nonempty inside

theorem prepare_poly : ComputableInPolyTime prepare I Prep := by
  let J := encPair I Ss
  let data := fst I Ss
  let sites := snd I Ss
  let ctx := (snd Ps C).comp data
  let bySite := sites.comp (fst J R)
  let row := snd J R
  let test := internal_poly.comp (bySite.prod row)
  have kept := filterWithInput (test := fun (p : Input × List Names) r => internal p.2 r) ctx test
  have cross := filterWithInput (test := fun (p : Input × List Names) r => !internal p.2 r) ctx (bool_not.comp test)
  have output := (((fst Ps C).comp data).prod kept).prod (cross.prod sites)
  have scan := Components.sites_poly.comp routing_poly
  exact output.comp (id'.prod scan)

private theorem ports_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => ports p.1 p.2) (encPair C S) S := by
  let J := encPair C S
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst C S)
  exact filterWithInput (test := fun (p : CNF Nat × Names) v => p.2.contains v) names
    (contains (fst J N).snd' (snd J N))

theorem regions_poly : ComputableInPolyTime regions Prep (encList Local) := by
  let J := encPair Prep S
  let base := fst Prep S
  let side := snd Prep S
  let data := ((fst I (encPair C Ss)).comp base).prod side
  let links := ((fst C Ss).comp ((snd I (encPair C Ss)).comp base)).prod side
  have each := (Components.slice_poly.comp data).prod (ports_poly.comp links)
  exact mapWithInput (f := region) ((snd C Ss).comp (snd I (encPair C Ss))) each

private theorem pins_poly :
    ComputableInPolyTime (fun p : Names × Word => pins p.1 p.2) (encPair S W) R :=
  mapWithInput (f := fun (p : Names × Word) v => (v,SameScopeTrim.value p.1 p.2 v)) (fst S W)
    ((snd (encPair S W) N).prod value_poly)

private theorem pin_input_poly :
    ComputableInPolyTime (fun p : Input × Clause Nat => pinInput p.1 p.2) (encPair I R) I := by
  let root := fst I R
  have unit : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := by fun_prop
  have ctx := listAppend' ((snd Ps C).comp root) ((ComputableInPolyTime.map unit).comp (snd I R))
  exact ((fst Ps C).comp root).prod ctx

private theorem inspect_poly : ComputableInPolyTime inspect Local Es := by
  let site := fst Local W
  let word := snd Local W
  have code := pins_poly.comp (((snd I S).comp site).prod word)
  have stored := ((fst I S).comp site).prod code
  have run := (snd I R).prod (solve_poly.comp pin_input_poly)
  have out := run.comp stored
  let query (r : Region) (w : Word) : Entry :=
    let code := pins r.2 w
    (code,solve (pinInput r.1 code))
  have each : ComputableInPolyTime (fun p : Region × Word => query p.1 p.2) (encPair Local W) E := out
  exact mapWithInput (f := query) ((assignments_poly 2).comp (snd I S)) each

theorem frame_poly : ComputableInPolyTime frame Prep F := by
  have table := (flatten E).comp ((ComputableInPolyTime.map inspect_poly).comp regions_poly)
  have allEntries : ComputableInPolyTime (fun p : Prepared => (regions p).flatMap inspect) Prep Es := by
    simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using table
  exact ((fst C Ss).comp (snd I (encPair C Ss))).prod allEntries

private theorem deny_poly : ComputableInPolyTime deny R R :=
  ComputableInPolyTime.map ((fst N B).prod (bool_not.comp (snd N B)))

private theorem lower_poly : ComputableInPolyTime lower F C := by
  let yes := const (encIn := E) (encOut := Reply) (some true)
  let bad := bool_not.comp (beq (snd R Reply) yes)
  have rejected := (filter bad).comp (snd C Es)
  have denyRow := deny_poly.comp (fst R Reply)
  exact listAppend' (fst C Es) ((ComputableInPolyTime.map denyRow).comp rejected)

private theorem upper_poly : ComputableInPolyTime upper F C := by
  let no := const (encIn := E) (encOut := Reply) (some false)
  let bad := beq (snd R Reply) no
  have rejected := (filter bad).comp (snd C Es)
  have denyRow := deny_poly.comp (fst R Reply)
  exact listAppend' (fst C Es) ((ComputableInPolyTime.map denyRow).comp rejected)

private theorem fits_poly : ComputableInPolyTime fits (encList Local) B := by
  have width := (length_list N).comp (snd I S)
  exact allWithInput (test := fun (_ : List Region) r => decide (r.2.length ≤ 2)) id'
    ((unary_le' width (const 2)).comp (snd (encList Local) Local))

private theorem decide_frame_poly : ComputableInPolyTime decideFrame F Reply := by
  have low := TwoSAT.computableInPolyTime_solve.comp lower_poly
  have high := TwoSAT.computableInPolyTime_solve.comp upper_poly
  exact low.ite (const (some true)) (high.ite (const none) (const (some false)))

theorem run_poly : ComputableInPolyTime run I Reply := by
  have admissible := fits_poly.comp regions_poly
  have table := decide_frame_poly.comp frame_poly
  have runPrepared := admissible.ite table (const none)
  have narrowCheck : ComputableInPolyTime narrow (encList R) B := by
    unfold narrow
    exact allWithInput (test := fun (_ : CNF Nat) (c : Clause Nat) => decide (c.length ≤ 2)) id'
      (unary_le' ((length_list L).comp (snd (encList R) R)) (const 2))
  exact (narrowCheck.comp (snd Ps C)).ite (runPrepared.comp prepare_poly) (const none)

private def packetPair : List HeadBudget.Packet :=
  [(((0,true),(1,true)),[]),(((2,true),(3,true)),[])]

private def joined : Input :=
  (packetPair,[[(0,false),(8,false)],[(8,true),(0,true)],
    [(12,true),(4,true)],[(4,false),(12,false)],
    [(Native.left 0,true),(Native.left 1,true)]])

theorem joined_controls :
    Components.solveBySites joined = none ∧ run joined = some true ∧
      (frame (prepare joined)).2.length = 12 := by
  decide +kernel

private def blocked : Input :=
  (joined.1,joined.2 ++ [[(0,false)],[(2,false)],[(4,false)],[(6,false)]])

private def wide : Input :=
  (joined.1,joined.2 ++ [[(Native.right 0,true),(16,true)]])

theorem interface_controls :
    run blocked = some false ∧ fits (regions (prepare wide)) = false ∧ run wide = none := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Interface
