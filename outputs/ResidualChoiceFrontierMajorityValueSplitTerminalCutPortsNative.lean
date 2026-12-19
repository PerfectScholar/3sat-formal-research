import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsDecision
import ResidualChoiceFrontierMajorityValueSplitTerminalCutBranchNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open SignedSharing (Form Triple encForm encTriple)
open Merge (Edges connected_poly)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev F := encForm
private abbrev T := encTriple
private abbrev K := encList N
private abbrev G := encList E
private abbrev Q := encPair F E
private abbrev View := encPair E K
private abbrev R := encPair Q View
private abbrev O := encOption B

theorem rowNames_poly : ComputableInPolyTime Pivot.rowNames T K :=
  cons' (fst N E) (cons' (snd N E).fst' (cons' (snd N E).snd' (const ([] : Names))))

theorem isPort_poly : ComputableInPolyTime (fun p : Ends × Nat => isPort p.1 p.2) (encPair E N) B := by
  let ports := fst E N
  let v := snd E N
  exact bool_or' (beq v ports.fst') (beq v ports.snd')

theorem touches_poly : ComputableInPolyTime (fun p : Names × Triple => touches p.1 p.2) (encPair K T) B := by
  let args := encPair K T
  let keys := (fst args N).fst'
  let x := snd args N
  exact anyWithInput (test := fun (p : Names × Triple) (x : Nat) => p.1.contains x)
    (rowNames_poly.comp (snd K T)) (contains keys x)

theorem body_poly : ComputableInPolyTime (fun p : Form × Names => body p.1 p.2) (encPair F K) F := by
  let args := encPair F K
  have live := touches_poly.comp ((fst args T).snd'.prod (snd args T))
  exact filterWithInput (test := fun (p : Form × Names) r => touches p.2 r) (fst F K) live

theorem exterior_poly : ComputableInPolyTime (fun p : Form × Names => exterior p.1 p.2) (encPair F K) F := by
  let args := encPair F K
  have live := touches_poly.comp ((fst args T).snd'.prod (snd args T))
  exact filterWithInput (test := fun (p : Form × Names) r => !touches p.2 r)
    (fst F K) (bool_not.comp live)

theorem closedCheck_poly : ComputableInPolyTime (fun p : Form × Ends × Names => closedCheck p.1 p.2.1 p.2.2)
    (encPair F View) B := by
  let args := encPair F View
  let row := encPair args T
  let p := (fst row N).fst'.snd'
  let x := snd row N
  have onPort := isPort_poly.comp (p.fst'.prod x)
  have okay := bool_or' (contains p.snd' x) onPort
  have allNames := allWithInput (test := fun (p : (Form × Ends × Names) × Triple) (x : Nat) =>
    p.1.2.2.contains x || isPort p.1.2.1 x) (rowNames_poly.comp (snd args T)) okay
  have relevant := body_poly.comp ((fst F View).prod (snd F View).snd')
  exact allWithInput (test := fun (p : Form × Ends × Names) r =>
    (Pivot.rowNames r).all fun x => p.2.2.contains x || isPort p.2.1 x) relevant allNames

theorem checkRegion_poly : ComputableInPolyTime (fun p : Query × Ends × Names => checkRegion p.1 p.2.1 p.2.2) R B := by
  let q := fst Q View
  let p := snd Q View
  let inside := p.snd'
  have a := bool_not.comp (contains inside p.fst'.fst')
  have b := bool_not.comp (contains inside p.fst'.snd')
  have s := bool_not.comp (contains inside q.snd'.fst')
  have t := bool_not.comp (contains inside q.snd'.snd')
  have closed := closedCheck_poly.comp (q.fst'.prod p)
  exact (bool_and' (bool_and' (bool_and' (bool_and' a b) s) t) closed).of_enc_eq (fun _ => rfl)

theorem summary_poly : ComputableInPolyTime (fun p : Ends × Bool => summary p.1 p.2) (encPair E B) F := by
  let p := fst E B
  have row := p.fst'.prod (p.snd'.prod p.snd')
  have singleton := cons' row (const ([] : Form))
  exact (snd E B).ite (const []) singleton

theorem replaced_poly : ComputableInPolyTime (fun z : (Query × Ends × Names) × Bool =>
      replaced z.1.1 z.1.2.1 z.1.2.2 z.2) (encPair R B) Q := by
  let q := (fst R B).fst'
  let v := (fst R B).snd'
  have out := exterior_poly.comp (q.fst'.prod v.snd')
  have extra := summary_poly.comp (v.fst'.prod (snd R B))
  exact (listAppend' out extra).prod q.snd'

theorem tryReplace_poly : ComputableInPolyTime (fun p : Query × Ends × Names => tryReplace p.1 p.2.1 p.2.2) R Q := by
  let q := fst Q View
  let p := snd Q View
  have group := body_poly.comp (q.fst'.prod p.snd')
  have check := Branch.solve_poly.comp (group.prod p.fst')
  have known := optionElimWithInput (body := fun (p : Query × Ends × Names) b =>
    replaced p.1 p.2.1 p.2.2 b) check q replaced_poly
  exact (checkRegion_poly.ite known q).of_enc_eq (fun p => by
    by_cases h : checkRegion p.1 p.2.1 p.2.2 = true <;> simp [tryReplace,h])

theorem primal_poly : ComputableInPolyTime primal F G := by
  let r := snd N E
  have rotation : ComputableInPolyTime rotate T T := r.fst'.prod ((fst N E).prod r.snd')
  exact support_poly.comp (listAppend' id' (map rotation))

theorem interiorGraph_poly : ComputableInPolyTime (fun p : Query => interiorGraph p.1 p.2) Q G := by
  let ends := snd F E
  have g := primal_poly.comp (fst F E)
  have one := Branch.withoutVertex_poly.comp (g.prod ends.fst')
  exact (Branch.withoutVertex_poly.comp (one.prod ends.snd')).of_enc_eq (fun _ => rfl)

theorem interiorNames_poly : ComputableInPolyTime (fun p : Query => interiorNames p.1 p.2) Q K := by
  have visible := Pivot.names_poly.comp (fst F E)
  have check := isPort_poly.comp ((fst Q N).snd'.prod (snd Q N))
  exact filterWithInput (test := fun (q : Query) n => !isPort q.2 n) visible (bool_not.comp check)

theorem flood_poly : ComputableInPolyTime (fun p : (Edges × Names) × Nat => flood p.1.1 p.1.2 p.2)
    (encPair (encPair G K) N) K := by
  let args := encPair (encPair G K) N
  let q := fst args N
  let x := snd args N
  have check := connected_poly.comp (q.fst'.fst'.prod (q.snd'.prod x))
  have compute := filterWithInput (test := fun (p : (Edges × Names) × Nat) n => Merge.connected p.1.1 p.2 n)
    (fst (encPair G K) N).snd' check
  exact compute.of_enc_eq (fun _ => rfl)

theorem parts_poly : ComputableInPolyTime (fun p : Query => parts p.1 p.2) Q (encList K) := by
  have each := mapWithInput (f := fun (c : Edges × Names) n => flood c.1 c.2 n) (snd G K) flood_poly
  have all := each.comp (interiorGraph_poly.prod interiorNames_poly)
  exact (AutarkyProfile.dedup_poly K).comp all

theorem ground_poly : ComputableInPolyTime (fun p : Query => ground p.1 p.2) Q F := by
  let packet := encPair Q T
  have test := isPort_poly.comp ((fst packet N).fst'.snd'.prod (snd packet N))
  have onlyPorts := allWithInput (test := fun (p : Query × Triple) n => isPort p.1.2 n)
    (rowNames_poly.comp (snd Q T)) test
  exact filterWithInput (test := fun (p : Query) r => (Pivot.rowNames r).all (isPort p.2)) (fst F E) onlyPorts

theorem pinRow_poly : ComputableInPolyTime (fun p : Ends × Triple => rowEval p.2 (portValue p.1))
    (encPair E T) B := by
  let s := (fst E T).fst'
  let r := snd E T
  have x := beq r.fst' s
  have y := beq r.snd'.fst' s
  have z := beq r.snd'.snd' s
  exact bool_or' (beq x y) (beq x z)

theorem groundCheck_poly : ComputableInPolyTime (fun p : Query => groundCheck p.1 p.2) Q B :=
  allWithInput (test := fun (q : Query) r => rowEval r (portValue q.2)) ground_poly
    (pinRow_poly.comp ((fst Q T).snd'.prod (snd Q T)))

theorem report_poly : ComputableInPolyTime report (encList O) O := by
  have no := contains (id' (encIn := encList O)) (const (encOut := O) (some false))
  have happy := beq (snd (encList O) O) (const (encOut := O) (some true))
  have every := allWithInput (test := fun (_ : List (Option Bool)) b => b == some true)
    (id' (encIn := encList O)) happy
  exact no.ite (const (some false)) (every.ite (const (some true)) (const none))

theorem reports_poly : ComputableInPolyTime reports Q (encList O) := by
  let q := fst Q K
  let inside := snd Q K
  have group := body_poly.comp (q.fst'.prod inside)
  have check := Branch.solve_poly.comp (group.prod q.snd')
  exact mapWithInput (f := fun (q : Query) inside => Branch.solve (body q.1 inside,q.2)) parts_poly check

theorem componentSolve_poly : ComputableInPolyTime componentSolve Q O := by
  let ports := snd F E
  have bad := bool_or' (beq ports.fst' ports.snd') (bool_not.comp groundCheck_poly)
  exact bad.ite (const (some false)) (report_poly.comp reports_poly)

theorem solve_poly : ComputableInPolyTime solve Q O := by
  have run := optionElimWithInput (body := fun (_ : Query) b => some b)
    componentSolve_poly Branch.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : componentSolve q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
