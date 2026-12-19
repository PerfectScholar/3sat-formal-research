import ResidualCyclicWindowAffinePortSymmetryRepair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineRows (Eqn)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)

set_option maxHeartbeats 2700000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime clauseCheck

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev P := encPair B B
private abbrev T := encPair P P
private abbrev K := encPair N N
private abbrev O := GuardImplicationTable.encOracle

private theorem scope_poly : ComputableInPolyTime scope R K := by
  let a := headD (encA := L) (encL := R) (0,false)
  let b := listHeadDWithInput (listTail L) a
  exact a.fst'.prod b.fst'

private theorem allowed_poly :
    ComputableInPolyTime (fun p : (Oracle × Scope) × Bits => allowed p.1.1 p.1.2 p.2)
      (encPair (encPair O K) P) B := by
  let q := fst (encPair O K) P
  let b := snd (encPair O K) P
  let low := q.snd'.fst'.prod (bool_not.comp b.fst')
  let high := q.snd'.snd'.prod (bool_not.comp b.snd')
  let r := cons' low (cons' high (const (encOut := R) []))
  exact bool_not.comp (clauseCheck_poly.comp (q.fst'.prod r))

attribute [local irreducible] allowed in
private theorem tableAt_poly :
    ComputableInPolyTime (fun p : Oracle × Scope => tableAt p.1 p.2) (encPair O K) T := by
  let use (a b : Bool) := allowed_poly.comp ((id' (encIn := encPair O K)).prod (const (encOut := P) (a,b)))
  exact ((use false false).prod (use false true)).prod ((use true false).prod (use true true))

private theorem normals_poly : ComputableInPolyTime normals T (encList P) :=
  ComputableInPolyTime.of_finite _

private theorem equation_poly :
    ComputableInPolyTime (fun p : Scope × Bits => equation p.1 p.2) (encPair K P) E := by
  let d := snd K P
  let a := fst K P
  let one := d.fst'.ite (cons' a.fst' (const (encOut := encList N) [])) (const [])
  let two := d.snd'.ite (cons' a.snd' (const (encOut := encList N) [])) (const [])
  exact encAffineEquation_mk_polyTime N (listAppend' one two) (const false)

attribute [local irreducible] tableAt normals equation in
private theorem onScope_poly :
    ComputableInPolyTime (fun p : Oracle × Scope => onScope p.1 p.2) (encPair O K) G :=
  mapWithInput (f := fun (p : Oracle × Scope) d => equation p.2 d)
    (normals_poly.comp tableAt_poly) (equation_poly.comp ((fst (encPair O K) P).snd'.prod (snd (encPair O K) P)))

private theorem scopes_poly : ComputableInPolyTime scopes F (encList K) :=
  (AutarkyProfile.dedup_poly K).comp (map scope_poly)

attribute [local irreducible] onScope scopes GuardImplicationTable.build in
theorem board_poly : ComputableInPolyTime board F G := by
  let context := encPair O (encList K)
  let cache := GuardImplicationTable.build_poly.prod scopes_poly
  let request := (fst context K).fst'.prod (snd context K)
  let query := flatMapWithInput (f := fun (p : Oracle × List Scope) s => onScope p.1 s)
    (snd O (encList K)) (onScope_poly.comp request)
  exact query.comp cache

#print axioms board_poly

namespace Repair

open AffineAbsorption (State)

private abbrev S := encPair G F
private abbrev W := encPair S B
private abbrev Out := encOption B
private abbrev Query := encPair S L

private theorem retained_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => retained p.1 p.2) (encPair F L) F := by
  let q := fst (encPair F L) R
  let r := snd (encPair F L) R
  have keep : ComputableInPolyTime (fun p : (CNF Nat × Literal Nat) × Clause Nat => !(p.2.contains p.1.2))
      (encPair (encPair F L) R) B := (bool_not.comp (contains r q.snd')).of_enc_eq fun _ => rfl
  exact filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => !(r.contains p.2)) (fst F L) keep

private theorem pin_poly : ComputableInPolyTime AffineClauseLearning.pin L E :=
  encAffineEquation_mk_polyTime N (cons' (fst N B) (const [])) (snd N B)

attribute [local irreducible] retained in
private theorem pinAt_poly : ComputableInPolyTime (fun p : State × Literal Nat => pinAt p.1 p.2) Query S := by
  let q := fst S L
  let l := snd S L
  exact (cons' (pin_poly.comp l) q.fst').prod (retained_poly.comp (q.snd'.prod l))

private theorem directions_poly : ComputableInPolyTime Homogeneous.directions G G :=
  map (encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N (id' (encIn := E))) (const false))

attribute [local irreducible] retained board Homogeneous.directions in
private theorem directionBoard_poly :
    ComputableInPolyTime (fun p : State × Literal Nat => directionBoard p.1 p.2) Query G := by
  let q := fst S L
  let locked := board_poly.comp (retained_poly.comp (q.snd'.prod (snd S L)))
  exact listAppend' (directions_poly.comp q.fst') locked

attribute [local irreducible] directionBoard XORSAT.solve in
theorem movable_poly : ComputableInPolyTime (fun p : State × Literal Nat => movable p.1 p.2) Query B := by
  let col := (snd S L).fst'
  let force := encAffineEquation_mk_polyTime N (cons' col (const [])) (const true)
  exact XORSAT.computableInPolyTime_solve.comp (cons' force directionBoard_poly)

attribute [local irreducible] movable in
private theorem eligible_poly : ComputableInPolyTime (fun p : State × Literal Nat => eligible p.1 p.2) Query B := by
  let row := snd Query R
  let lit := (fst Query R).snd'
  let present := anyWithInput (test := fun (p : State × Literal Nat) r => r.contains p.2)
    (fst S L).snd' (contains row lit)
  exact bool_and' present movable_poly

attribute [local irreducible] eligible in
private theorem select_poly :
    ComputableInPolyTime (fun p : Clause Nat × State => select p.1 p.2) (encPair R S) (encOption L) := by
  let a := (fst (encPair R S) L).snd'
  let l := snd (encPair R S) L
  exact findWithInput (test := fun (p : Clause Nat × State) l => eligible p.2 l)
    (fst R S) (eligible_poly.comp (a.prod l))

attribute [local irreducible] select pinAt in
theorem step_poly : ComputableInPolyTime (fun p : Clause Nat × Work => step p.1 p.2) (encPair R W) W := by
  let w := snd R W
  let packed := encPair R W
  let chosen := select_poly.comp ((fst R W).prod w.fst')
  let update := ((pinAt_poly.comp ((fst packed L).snd'.fst'.prod (snd packed L))).prod (const (encOut := B) false))
  let install := optionElimWithInput (body := fun (p : Clause Nat × Work) l => (pinAt p.2.1 l,false))
    chosen (w.fst'.prod (const (encOut := B) true)) update
  exact (w.snd'.ite w install).of_enc_eq fun p => by
    by_cases h : p.2.2 = true <;> simp [step,h]

def growth (ls : Clause Nat) : Nat := 32 * (R ls).length + 60

private theorem pin_length {ls : Clause Nat} {l : Literal Nat} (used : l ∈ ls) :
    (E (AffineClauseLearning.pin l)).length ≤ 4 * (R ls).length + 6 := by
  have bits := (length_le_encPair_left N B l).trans (length_le_encList_of_mem L used)
  change (N l.1).length ≤ (R ls).length at bits
  rw [show E = encAffineEquation N from rfl,encAffineEquation_apply,length_encPair]
  simp only [AffineClauseLearning.pin,encBool_apply,List.length_singleton,encList_cons,encList_nil,List.length_nil,List.length_append,length_frame]
  omega

attribute [local irreducible] select retained in
theorem step_growth (ls : Clause Nat) (w : Work) :
    (W (step ls w)).length ≤ (W w).length + growth ls := by
  unfold step
  split
  · omega
  · cases hit : select ls w.1 with
    | none => simp [encBool_apply]
    | some l =>
      have bits := pin_length (select_mem hit).1
      have rest : (F (retained w.1.2 l)).length ≤ (F w.1.2).length :=
        length_encList_sublist R (by unfold retained; exact List.filter_sublist)
      have added : (G (AffineClauseLearning.pin l :: w.1.1)).length =
          2 * (E (AffineClauseLearning.pin l)).length + 1 + (G w.1.1).length := by
        change ((encList E) (AffineClauseLearning.pin l :: w.1.1)).length = _
        simp only [encList_cons,List.length_append,length_frame]
        rfl
      change (W ((AffineClauseLearning.pin l :: w.1.1,retained w.1.2 l),false)).length ≤ _
      simp only [length_encPair,encBool_apply,List.length_singleton]
      rw [added]
      unfold growth
      omega

attribute [local irreducible] step in
theorem close_poly : ComputableInPolyTime close S S := by
  let rows := snd G F
  let ls := ((AutarkyProfile.dedup_poly L).comp (flatten L)).comp rows
  let count := (length_list R).comp rows
  let start := (id' (encIn := S)).prod (const (encOut := B) false)
  have cap := ((PolyBounded.const 32).mul ls.polyBounded_length).add (.const 60)
  have loop := iterateWith_of_bounded_growth (step := step) ls count start step_poly cap
    (fun s w => step_growth s.2.flatten.dedup w)
  exact loop.fst'

attribute [local irreducible] close RegionalFeedback.decideState in
theorem decideState_poly : ComputableInPolyTime decideState S Out :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    (RegionalFeedback.decideState_poly.comp close_poly) (const none)

#print axioms movable_poly
#print axioms step_growth
#print axioms close_poly
#print axioms decideState_poly

end Repair

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry
