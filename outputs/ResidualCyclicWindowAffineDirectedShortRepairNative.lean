import ResidualCyclicWindowAffineDirectedShortRepairRounds

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 3200000
set_option maxRecDepth 18200
attribute [local irreducible] ComputableInPolyTime GuardImplicationTable.build

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev S := encPair G F
private abbrev O := GuardImplicationTable.encOracle
private abbrev C := encPair S (encPair O K)
private abbrev M := encPair L N
private abbrev Bank := encList M
private abbrev W := encPair S B
private abbrev Out := encOption B

private theorem project_poly : ComputableInPolyTime project S G :=
  AffineRows.project_poly.comp ((fst G F).prod (AffineAbsorption.hidden_poly.comp (id'.prod (const []))))

attribute [local irreducible] project in
theorem prepare_poly : ComputableInPolyTime prepare S C :=
  (project_poly.prod (snd G F)).prod ((GuardImplicationTable.build_poly.comp (snd G F)).prod
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G F)))

private theorem support_poly : ComputableInPolyTime support M K :=
  cons' (fst L N).fst' (cons' (snd L N) (const []))

attribute [local irreducible] support Repair.turnRow GuardedPrivateEnvelope.possible in
private theorem rowAccepted_poly : ComputableInPolyTime
    (fun p : (Oracle × Move) × Clause Nat => rowAccepted p.1.1 p.1.2 p.2)
    (encPair (encPair O M) R) B := by
  let q := fst (encPair O M) R
  let row := snd (encPair O M) R
  let after := Repair.turn_row_poly.comp ((support_poly.comp q.snd').prod row)
  let disjunction := cons' q.snd'.fst' after
  exact bool_not.comp (GuardedPrivateEnvelope.possible_poly.comp (q.fst'.prod disjunction))

private theorem touched_poly : ComputableInPolyTime (fun p : Names × Clause Nat => Repair.touched p.1 p.2)
    (encPair K R) B := by
  let a := fst (encPair K R) L
  let l := snd (encPair K R) L
  exact anyWithInput (test := fun (p : Names × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd K R) (contains a.fst' l.fst')

attribute [local irreducible] Repair.touched in
private theorem inside_poly : ComputableInPolyTime (fun p : Names × CNF Nat => Repair.inside p.1 p.2)
    (encPair K F) F :=
  filterWithInput (test := fun (p : Names × CNF Nat) r => Repair.touched p.1 r)
    (snd K F) (touched_poly.comp ((fst (encPair K F) R).fst'.prod (snd (encPair K F) R)))

attribute [local irreducible] Repair.inside support rowAccepted in
theorem transports_poly : ComputableInPolyTime
    (fun p : Oracle × (CNF Nat × Move) => transports p.1 p.2.1 p.2.2)
    (encPair O (encPair F M)) B := by
  let Q := encPair O (encPair F M)
  let d := snd O (encPair F M)
  let query := fst Q R
  let row := snd Q R
  let active := inside_poly.comp ((support_poly.comp d.snd').prod d.fst')
  let verdict := rowAccepted_poly.comp ((query.fst'.prod query.snd'.snd').prod row)
  exact allWithInput (test := fun (p : Oracle × (CNF Nat × Move)) r => rowAccepted p.1 p.2.2 r)
    active verdict

attribute [local irreducible] Repair.homogeneous support transports in
private theorem eligible_poly : ComputableInPolyTime (fun p : Context × Move => eligible p.1 p.2)
    (encPair C M) B := by
  let q := fst C M
  let p := snd C M
  let names := q.snd'.snd'
  let has := bool_and' (contains names p.fst'.fst') (contains names p.snd')
  let affine := Repair.homogeneous_poly.comp (q.fst'.fst'.prod (support_poly.comp p))
  let boolean := transports_poly.comp (q.snd'.fst'.prod (q.fst'.snd'.prod p))
  exact bool_and' (bool_and' has affine) boolean

attribute [local irreducible] prepare eligible in
private theorem choose_poly : ComputableInPolyTime (fun p : List Move × State => choose p.1 p.2)
    (encPair Bank S) (encOption M) := by
  let D := encPair Bank C
  let verdict := eligible_poly.comp ((fst D M).snd'.prod (snd D M))
  let scan := findWithInput (test := fun (q : List Move × Context) m => eligible q.2 m)
    (fst Bank C) verdict
  exact scan.comp ((fst Bank S).prod (prepare_poly.comp (snd Bank S)))

private theorem fix_poly : ComputableInPolyTime (fun p : State × Literal Nat => fix p.1 p.2) (encPair S L) S := by
  let a := fst S L
  let l := snd S L
  let pin := encAffineEquation_mk_polyTime N (cons' l.fst' (const [])) l.snd'
  let body := TwoTerminal.restrict_poly.comp (a.snd'.prod l)
  exact (cons' pin a.fst').prod body

attribute [local irreducible] choose fix in
theorem step_poly : ComputableInPolyTime (fun p : List Move × Work => step p.1 p.2) (encPair Bank W) W := by
  let w := snd Bank W
  let packed := encPair Bank W
  let found := choose_poly.comp ((fst Bank W).prod w.fst')
  have update : ComputableInPolyTime (fun p : (List Move × Work) × Move => (fix p.1.2.1 p.2.1,false))
      (encPair packed M) W :=
    (fix_poly.comp ((fst packed M).snd'.fst'.prod (snd packed M).fst')).prod (const (encOut := B) false)
  let install := optionElimWithInput (body := fun (p : List Move × Work) m => (fix p.2.1 m.1,false))
    found (w.fst'.prod (const (encOut := B) true)) update
  exact (w.snd'.ite w install).of_enc_eq fun p => by
    by_cases h : p.2.2 = true <;> simp [step,h]

private theorem restrict_size (f : CNF Nat) (l : Literal Nat) :
    (F (f.restrict l.1 l.2)).length ≤ (F f).length :=
  (length_encList_map_le _ _ fun _ _ => length_encList_sublist _ List.filter_sublist).trans
    (length_encList_sublist _ List.filter_sublist)

def growth (bank : List Move) : Nat := 32 * (Bank bank).length + 60

private theorem pin_length {bank : List Move} {p : Move} (used : p ∈ bank) :
    (E (AffineClauseLearning.pin p.1)).length ≤ 4 * (Bank bank).length + 6 := by
  have bits := (length_le_encPair_left N B p.1).trans ((length_le_encPair_left L N p).trans
    (length_le_encList_of_mem M used))
  change (N p.1.1).length ≤ (Bank bank).length at bits
  rw [show E = encAffineEquation N from rfl,encAffineEquation_apply,length_encPair]
  simp only [AffineClauseLearning.pin,encBool_apply,List.length_singleton,encList_cons,encList_nil,
    List.length_nil,List.length_append,length_frame]
  omega

attribute [local irreducible] choose in
theorem step_growth (bank : List Move) (w : Work) :
    (W (step bank w)).length ≤ (W w).length + growth bank := by
  unfold step
  split
  · omega
  · cases hit : choose bank w.1 with
    | none => simp [encBool_apply]
    | some p =>
      have bits := pin_length (choose_mem hit).1
      have rest := restrict_size w.1.2 p.1
      have added : (G (AffineClauseLearning.pin p.1 :: w.1.1)).length =
          2 * (E (AffineClauseLearning.pin p.1)).length + 1 + (G w.1.1).length := by
        change ((encList E) (AffineClauseLearning.pin p.1 :: w.1.1)).length = _
        simp only [encList_cons,List.length_append,length_frame]
        rfl
      change (W ((AffineClauseLearning.pin p.1 :: w.1.1,w.1.2.restrict p.1.1 p.1.2),false)).length ≤ _
      simp only [length_encPair,encBool_apply,List.length_singleton]
      rw [added]
      unfold growth
      omega

theorem candidates_poly : ComputableInPolyTime candidates K Bank := by
  let h := fst K L
  let l := snd K L
  let part := encPair K L
  let named := (fst part N).snd'.prod (snd part N)
  let partners := mapWithInput (f := fun (p : Names × Literal Nat) v => (p.2,v)) h named
  exact flatMapWithInput (f := fun (ns : Names) l => ns.map (l,·))
    (by
      let each := snd K N
      let low := each.prod (const (encOut := B) false)
      let high := each.prod (const (encOut := B) true)
      exact flatMapWithInput (f := fun (_ : Names) v => [(v,false),(v,true)])
        id' (cons' low (cons' high (const (encOut := R) [])))) partners

attribute [local irreducible] candidates step in
theorem close_poly : ComputableInPolyTime close S S := by
  let ns := (CNF.computableInPolyTime_distinctVars N).comp (snd G F)
  let bank := candidates_poly.comp ns
  let count := (length_list N).comp ns
  let start := (id' (encIn := S)).prod (const (encOut := B) false)
  have cap := ((PolyBounded.const 32).mul bank.polyBounded_length).add (.const 60)
  have loop := iterateWith_of_bounded_growth (step := step) bank count start step_poly cap
    (fun s w => step_growth (candidates s.2.distinctVars) w)
  exact loop.fst'

attribute [local irreducible] XORSAT.solve RegionalFeedback.decideState in
private theorem inspect_poly : ComputableInPolyTime DirectedPortMask.inspect S Out :=
  ((listIsEmpty' R).comp (snd G F)).ite
    ((optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G F))) RegionalFeedback.decideState_poly

attribute [local irreducible] close DirectedPortMask.inspect in
theorem decideState_poly : ComputableInPolyTime decideState S Out :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    (inspect_poly.comp close_poly) (const none)

attribute [local irreducible] decideState DirectedPortMask.compile in
theorem tryMask_poly : ComputableInPolyTime (fun p : State × Literal Nat => tryMask p.1 p.2)
    (encPair S L) Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (decideState_poly.comp DirectedPortMask.compile_poly) (const none)

#print axioms prepare_poly
#print axioms transports_poly
#print axioms step_growth
#print axioms close_poly
#print axioms tryMask_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair
