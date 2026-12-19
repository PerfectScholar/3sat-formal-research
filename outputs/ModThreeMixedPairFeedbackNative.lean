import ModThreeMixedPairFeedback
import ModThreeMixedAliasResolutionNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull (Banks)
open PinSummary.ExteriorScope

set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev Bs := encList C
private abbrev O := GuardImplicationTable.encOracle

theorem meet_poly : ComputableInPolyTime (fun p : Banks × Banks => meet p.1 p.2) (encPair Bs Bs) Bs := by
  let q := encPair (encPair Bs Bs) C
  let x := fst q C
  let y := snd q C
  have rows : ComputableInPolyTime (fun p : (Banks × Banks) × CNF Nat => p.1.2.map (p.2 ++ ·)) q Bs :=
    mapWithInput (f := fun (p : (Banks × Banks) × CNF Nat) f => p.2 ++ f)
      (fst (encPair Bs Bs) C).snd' (listAppend' x.snd' y)
  exact flatMapWithInput (f := fun (p : Banks × Banks) f => p.2.map (f ++ ·)) (fst Bs Bs) rows

attribute [local irreducible] meet Relative.frame BinaryBankHull.summary in
theorem plan_poly : ComputableInPolyTime (fun p : Oracle × Banks × Banks => plan p.1 p.2.1 p.2.2)
    (encPair O (encPair Bs Bs)) (encOption C) :=
  BinaryBankHull.summary_poly.comp (Relative.frame_poly.comp
    ((fst O (encPair Bs Bs)).prod (meet_poly.comp (snd O (encPair Bs Bs)))))

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Relative.Feedback (State Setup setup)
open CoordinateMasks (coordinateTable_poly)
open Signatures (Trace encTrace prepare_poly)
open PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev S := encSystem
private abbrev Bs := encList C
private abbrev E := encPair R Bs
private abbrev Es := encList E
private abbrev P := encPair C (encPair S C)
private abbrev T := encPair C C
private abbrev J := encPair P T
private abbrev A := GuardImplicationTable.encOracle
private abbrev L := encPair E E
private abbrev H := encPair R (encPair R C)
private abbrev Q := encPair P C
private abbrev O := encOption B
private abbrev Base := encPair U S
private abbrev InputCode := encPair U (encPair S C)
private abbrev TraceCode := encPair U (encPair encTrace C)

theorem cards_poly : ComputableInPolyTime (fun p : System × CNF Nat => cards p.1 p.2) (encPair S C) Es := by
  let arg := fst (encPair S C) R
  let row := snd (encPair S C) R
  let input := arg.fst'.prod row
  have keep : ComputableInPolyTime (fun p : System × CNF Nat => p.2.filter (Split.ready p.1)) (encPair S C) C :=
    filterWithInput (test := fun (p : System × CNF Nat) d => Split.ready p.1 d) (snd S C) (Split.ready_poly.comp input)
  exact mapWithInput (f := fun (p : System × CNF Nat) d => (d,Split.banks p.1 d)) keep
    (row.prod (Split.banks_poly.comp input))

theorem pairs_poly : ComputableInPolyTime pairs Es (encList L) := by
  let ctx := fst (encPair Es E) E
  let right := snd (encPair Es E) E
  have inner : ComputableInPolyTime (fun p : List Card × Card => p.1.map (p.2, ·)) (encPair Es E) (encList L) := by
    exact mapWithInput (f := fun (p : List Card × Card) b => (p.2,b)) (fst Es E) (ctx.snd'.prod right)
  exact flatMapWithInput (f := fun (xs : List Card) a => xs.map (a, ·)) (id' (encIn := Es)) inner

attribute [local irreducible] PairHull.plan in
theorem candidate_poly : ComputableInPolyTime (fun p : Oracle × Card × Card => candidate p.1 p.2.1 p.2.2)
    (encPair A L) (encOption H) := by
  let q := encPair A L
  let left := (snd A L).fst'
  let right := (snd A L).snd'
  let found := PairHull.plan_poly.comp ((fst A L).prod (left.snd'.prod right.snd'))
  let input := fst q C
  let out := snd q C
  let insert := (left.fst'.comp input).prod ((right.fst'.comp input).prod out)
  let mapResult := optionMapWithInput (f := fun (p : Oracle × Card × Card) g => (p.2.1.1,p.2.2.1,g)) found insert
  exact (beq left.fst' right.fst').ite (const none) mapResult

attribute [local irreducible] pairs candidate cards GuardImplicationTable.build in
theorem select_poly : ComputableInPolyTime (fun p : Setup × State => select p.1 p.2) J (encOption H) := by
  let q := encPair A Es
  let ctx := fst q L
  let item := snd q L
  have scan : ComputableInPolyTime (fun p : Oracle × List Card => (pairs p.2).findSome?
      (fun t => candidate p.1 t.1 t.2)) q (encOption H) :=
    findSome_poly (encA := L) (encO := H)
      (offer := fun (p : Oracle × List Card) t => candidate p.1 t.1 t.2)
      (pairs_poly.comp (snd A Es)) (candidate_poly.comp (ctx.fst'.prod item))
  let cfg := fst P T
  let s := snd P T
  have args : ComputableInPolyTime (fun p : Setup × State =>
      (GuardImplicationTable.build (context p.1 p.2),cards p.1.2.1 p.2.2)) J q :=
    (GuardImplicationTable.build_poly.comp (listAppend' cfg.snd'.snd' s.fst')).prod
      (cards_poly.comp (cfg.snd'.fst'.prod s.snd'))
  exact scan.comp args

theorem discard_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat × CNF Nat => discard p.1 p.2.1 p.2.2)
    H C := by
  let pair := fst H R
  let row := snd H R
  let drop := bool_or' (beq row pair.fst') (beq row pair.snd'.fst')
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat × CNF Nat) d => !(d == p.1 || d == p.2.1))
    (snd R (encPair R C)).snd' (bool_not.comp drop)

theorem install_poly : ComputableInPolyTime (fun p : (Setup × State) × Ticket => install p.1.1 p.1.2 p.2)
    (encPair J H) T := by
  let p := fst J H
  let t := snd J H
  let store := Relative.Feedback.absorb_poly.comp
    (p.fst'.fst'.prod (p.snd'.fst'.prod t.snd'.snd'))
  let pending := discard_poly.comp (t.fst'.prod (t.snd'.fst'.prod p.snd'.snd'))
  exact store.prod pending

attribute [local irreducible] select install in
theorem pairStep_poly : ComputableInPolyTime (fun p : Setup × State => pairStep p.1 p.2) J T :=
  optionElimWithInput (body := fun (p : Setup × State) t => install p.1 p.2 t)
    select_poly (snd P T) install_poly

attribute [local irreducible] Relative.Feedback.step pairStep in
theorem step_poly : ComputableInPolyTime (fun p : Setup × State => step p.1 p.2) J T := by
  let ctx := fst J T
  let next := snd J T
  let count := length_list R
  let smaller := unary_lt' (count.comp next.snd') (count.comp ctx.snd'.snd')
  have pick : ComputableInPolyTime (fun p : (Setup × State) × State =>
      if p.2.2.length < p.1.2.2.length then p.2 else pairStep p.1.1 p.1.2) (encPair J T) T := by
    apply (smaller.ite next (pairStep_poly.comp ctx)).of_enc_eq
    intro p
    by_cases h : p.2.2.length < p.1.2.2.length <;> simp [h]
  exact pick.comp ((id' (encIn := J)).prod Relative.Feedback.step_poly)

theorem state_bits (q : Setup × CNF Nat) (k : Nat) : (T ((step q.1)^[k] ([],q.2))).length ≤ (Q q).length := by
  have shape := round_shape q.1 q.2 k
  have store := (length_encList_sublist R shape.1).trans (length_le_encPair_left C (encPair S C) q.1)
  have waiting := length_encList_sublist R shape.2
  rw [length_encPair,length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 store) 1) waiting

attribute [local irreducible] step in
theorem close_poly : ComputableInPolyTime (fun p : Setup × CNF Nat => close p.1 p.2) Q T :=
  iterateWith (par := Prod.fst) (step := step) (fst P C) ((length_list R).comp (snd P C))
    ((const ([] : CNF Nat)).prod (snd P C)) step_poly PolyBounded.self (fun p k _ => state_bits p k)

attribute [local irreducible] close setup AliasResolution.rewriteSide Relative.Feedback.finish in
theorem firstPass_poly : ComputableInPolyTime (fun p : Nat × System × CNF Nat => firstPass p.1 p.2.1 p.2.2)
    InputCode O := by
  let n := fst U (encPair S C)
  let data := snd U (encPair S C)
  let key := n.prod data.fst'
  let side := AliasResolution.rewrite_poly.comp (key.prod data.snd')
  let cfg := Relative.Feedback.setup_poly.comp key
  exact Relative.Feedback.finish_poly.comp (n.prod (data.fst'.prod (close_poly.comp (cfg.prod side))))

private theorem orElse_elim (first old : Option Bool) : (first.orElse fun _ => old) = first.elim old some := by
  cases first <;> rfl

attribute [local irreducible] firstPass AliasResolution.verdict in
theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceCode O := by
  let n := fst U (encPair encTrace C)
  let tail := snd U (encPair encTrace C)
  let base := coordinateTable_poly.comp (n.prod tail.fst')
  let first := firstPass_poly.comp (n.prod (base.prod tail.snd'))
  have run := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    first AliasResolution.verdict_poly ((optionSome B).comp (snd TraceCode B))
  exact run.of_enc_eq fun p => by
    let a := firstPass p.1 (CoordinateMasks.coordinates p.1 p.2.1) p.2.2
    let b := AliasResolution.verdict p.1 p.2.1 p.2.2
    change O (a.orElse fun _ => b) = O (a.elim b some)
    exact congrArg O (orElse_elim a b)

attribute [local irreducible] verdict in
theorem solve_poly : ComputableInPolyTime solve encProblem O := by
  let sys := fst encInput C
  let side := snd encInput C
  let prepared := prepare_poly.comp sys
  let test := bool_and' (Split.input_checks_poly.comp sys)
    (checkSide_poly.comp ((encInput_width_polyTime sys).prod side))
  let ctx := fst encProblem encTrace
  let n := encInput_width_polyTime (sys.comp ctx)
  let traceIn := n.prod ((snd encProblem encTrace).prod (side.comp ctx))
  have run : ComputableInPolyTime (fun p : Problem × Trace => verdict p.1.1.width p.2 p.1.2)
      (encPair encProblem encTrace) O := verdict_poly.comp traceIn
  exact test.ite (optionElimWithInput (body := fun (q : Problem) ps => verdict q.1.width ps q.2)
    prepared (const (some false)) run) (const none)

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solvePairs (q : Dominance.Input) : Option Bool := ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.solve (problem q)

theorem solvePairs_exact {q : Dominance.Input} {b : Bool} (hit : solvePairs q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.solve_exact hit).trans (problem_exact q)

theorem solvePairs_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solvePairs (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solvePairs_exact hit).trans (Dominance.compile_exact cs)

theorem solvePairs_poly : ComputableInPolyTime solvePairs Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
