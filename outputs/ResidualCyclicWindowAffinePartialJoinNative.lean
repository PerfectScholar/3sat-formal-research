import ResidualCyclicWindowAffinePartialJoinSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev F := encCNF
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev C := encPair S K
private abbrev O := encOption B
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev A := encPair (encPair (encPair S S) K) G
private abbrev P := encPair (encPair K G) W
private abbrev I := encPair E U
private abbrev Replies := encList O

attribute [local irreducible] CutStream.cutBoard AffineRelativeBasis.select in
theorem cutRows_poly : ComputableInPolyTime (fun p : Rows × Names => CutStream.cutRows p.1 p.2) (encPair G K) G :=
  AffineRelativeBasis.select_poly.comp (CutStream.cutBoard_poly.prod (fst G K))

attribute [local irreducible] CutStream.cutRows Marginal.projectTo AffineRows.project in
theorem prepare_poly : ComputableInPolyTime (fun p : State × Names => prepare p.1 p.2) C A := by
  let s := fst S K
  let g := snd S K
  let affine := s.fst'.prod g
  let ordinary := s.snd'.prod g
  let left := (Marginal.projectTo_poly.comp affine).prod (TwoTerminal.localRows_poly.comp ordinary)
  let right := (AffineRows.project_poly.comp affine).prod (TwoTerminal.outsideRows_poly.comp ordinary)
  exact ((left.prod right).prod g).prod (cutRows_poly.comp affine)

attribute [local irreducible] TwoBitContraction.rim OneBitBranch.pin in
private theorem cell_poly (right : Bool) :
    ComputableInPolyTime (fun p : (Names × Eqn) × Bool => cell right p.1.1 p.1.2 p.2) (encPair (encPair K E) B) E := by
  cases right
  · exact OneBitBranch.pin_poly
  · let arg := fst (encPair K E) B
    let rhs := encAffineEquation_rhs_polyTime N arg.snd'
    exact encAffineEquation_mk_polyTime N (TwoBitContraction.rim_poly.comp arg) (bool_xor.comp (rhs.prod (snd (encPair K E) B)))

attribute [local irreducible] cell in
theorem pins_poly (right : Bool) :
    ComputableInPolyTime (fun p : (Names × Rows) × Word => pins right p.1.1 p.1.2 p.2) P G := by
  let arg := fst P I
  let item := snd P I
  let bit := listGetDWithInput arg.snd' item.snd' false
  let emit := (cell_poly right).comp ((arg.fst'.fst'.prod item.fst').prod bit)
  exact mapWithInput (f := fun (p : (Names × Rows) × Word) (q : Eqn × Nat) => cell right p.1.1 q.1 (p.2.getD q.2 false))
    ((zipIdx E).comp (fst (encPair K G) W).snd') emit

attribute [local irreducible] pins Component.solvePieces in
private theorem ask_poly (right : Bool) (cap : Nat) :
    ComputableInPolyTime (fun p : Frame × Word => if right then rightReply cap p.1 p.2 else leftReply cap p.1 p.2)
      (encPair A W) O := by
  let p := fst A W
  let b := snd A W
  let g := p.fst'.snd'
  let rows := p.snd'
  let extra := (pins_poly right).comp ((g.prod rows).prod b)
  let machine {f : Frame × Word → State} (extract : ComputableInPolyTime f (encPair A W) S) :=
    (Component.solvePieces_poly cap).comp ((listAppend' extract.fst' extra).prod extract.snd')
  cases right
  · exact machine p.fst'.fst'.fst'
  · exact machine p.fst'.fst'.snd'

attribute [local irreducible] leftReply rightReply meet in
theorem atWord_poly (cap : Nat) : ComputableInPolyTime (fun p : Frame × Word => atWord cap p.1 p.2)
    (encPair A W) O := by
  have m : ComputableInPolyTime meet (encPair O O) O := ComputableInPolyTime.of_finite _
  let left := ask_poly false cap
  let flag := beq left (const (encOut := O) (some false))
  exact flag.ite (const (encOut := O) (some false)) (m.comp (left.prod (ask_poly true cap)))

private theorem agenda_poly (rankCap : Nat) : ComputableInPolyTime (agenda rankCap) G Ws := by
  have read := listGetDWithInput (const (encIn := G) (encOut := encList Ws) (wordTable rankCap))
    (length_list E) []
  exact read.of_enc_eq fun _ => by rw [agenda,List.getD_eq_getElem?_getD]

private theorem verdict_poly : ComputableInPolyTime verdict Replies O := by
  let input := id' (encIn := Replies)
  let element := snd Replies O
  let yes := anyWithInput (test := fun (_ : List (Option Bool)) r => r == some true)
    input (beq element (const (encOut := O) (some true)))
  let no := allWithInput (test := fun (_ : List (Option Bool)) r => r == some false)
    input (beq element (const (encOut := O) (some false)))
  exact yes.ite (const (encOut := O) (some true)) (no.ite (const (encOut := O) (some false)) (const none))

attribute [local irreducible] agenda atWord verdict in
theorem scan_poly (rankCap localCap : Nat) : ComputableInPolyTime (scan rankCap localCap) A O := by
  let rank := (length_list E).comp (snd (encPair (encPair S S) K) G)
  let fits := unary_le' rank (const (encOut := U) rankCap)
  let todo := (agenda_poly rankCap).comp (snd (encPair (encPair S S) K) G)
  let rs := mapWithInput (f := atWord localCap) todo (atWord_poly localCap)
  exact (fits.ite (verdict_poly.comp rs) (const none)).of_enc_eq fun p => by
    by_cases h : p.2.length ≤ rankCap <;> simp [scan,h]

attribute [local irreducible] prepare scan in
theorem offer_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : State × Names => offer rankCap localCap p.1 p.2) C O :=
  (scan_poly rankCap localCap).comp prepare_poly

attribute [local irreducible] offer Marginal.layout in
theorem pick_poly (rankCap localCap : Nat) : ComputableInPolyTime (pick rankCap localCap) S O :=
  findSome_poly Marginal.layout_poly (offer_poly rankCap localCap)

attribute [local irreducible] pick ExteriorGate.solveResidual in
theorem solveResidual_poly (rankCap localCap : Nat) : ComputableInPolyTime (solveResidual rankCap localCap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (pick_poly rankCap localCap) (ExteriorGate.solveResidual_poly localCap)


attribute [local irreducible] pick Orientation.reduced in
private theorem branch_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch rankCap localCap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (pick_poly rankCap localCap).comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly (rankCap localCap : Nat) : ComputableInPolyTime (attempt rankCap localCap) S O := by
  have merge : ComputableInPolyTime Orientation.merge (encPair O O) O := ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)
  let orient (t : Bool) := (branch_poly rankCap localCap).comp
    (((fst U G).prod (const (encOut := B) t)).prod (snd U G))
  exact Orientation.recognized_poly.ite ((merge.comp ((orient false).prod (orient true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt ExteriorGate.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryCNF rankCap localCap) F O :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rankCap localCap).comp TwoEdgePaths.image_poly)
    (ExteriorGate.tryCNF_poly localCap)

#print axioms tryCNF_poly

#print axioms cutRows_poly
#print axioms prepare_poly
#print axioms pins_poly
#print axioms atWord_poly
#print axioms scan_poly
#print axioms offer_poly
#print axioms pick_poly
#print axioms solveResidual_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin
