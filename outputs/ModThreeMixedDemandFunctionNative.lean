import ModThreeMixedDemandFunction
import ModThreeMixedDemandSupportNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFunction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open ExclusiveChoice (Scope Demands)
open DemandSupport (compatible)
open Relative.Feedback (absorb)
open Signatures (Trace encTrace)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev D := encList V
private abbrev A := GuardImplicationTable.encOracle
private abbrev P := encPair C C
private abbrev T := encPair C D
private abbrev J := encPair P T
private abbrev Q := encPair P D
private abbrev H := encPair V C
private abbrev K := encPair V V
private abbrev Fm := encPair A K
private abbrev O := encOption B
private abbrev TraceCode := encPair U (encPair encTrace C)

theorem neighbors_poly : ComputableInPolyTime (fun p : Oracle × Scope × Nat => neighbors p.1 p.2.1 p.2.2)
    (encPair A (encPair V N)) V := by
  let k := encPair A (encPair V N)
  let box := fst k N
  let list := (snd A (encPair V N)).fst'
  let i := box.snd'.snd'
  let j := snd k N
  let check := DemandSupport.compatible_poly.comp (box.fst'.prod (i.prod j))
  let good := filterWithInput (test := fun (p : Oracle × Scope × Nat) j =>
    compatible p.1 p.2.2 j) list check
  exact (AutarkyProfile.dedup_poly N).comp good

private theorem arm_poly : ComputableInPolyTime (fun p : Nat × Scope => arm p.1 p.2) (encPair N V) R := by
  let head := (fst N V).prod (const (encOut := B) false)
  let pos := (id' (encIn := N)).prod (const (encOut := B) true)
  exact cons' head ((map pos).comp (snd N V))

attribute [local irreducible] neighbors in
theorem arms_poly : ComputableInPolyTime (fun p : Oracle × Scope × Scope => arms p.1 p.2.1 p.2.2) Fm C := by
  let arg := fst Fm N
  let i := snd Fm N
  let list := (snd A K).fst'
  let options := neighbors_poly.comp (arg.fst'.prod (arg.snd'.snd'.prod i))
  exact mapWithInput (f := fun (p : Oracle × Scope × Scope) i => arm i (neighbors p.1 p.2.2 i))
    list (arm_poly.comp (i.prod options))

attribute [local irreducible] arms in
theorem plan_poly : ComputableInPolyTime (fun p : Oracle × Scope × Scope => plan p.1 p.2.1 p.2.2)
    Fm (encOption C) := by
  let ready := allWithInput (test := fun (_ : CNF Nat) d => ExclusiveRows.short d)
    (id' (encIn := C)) (ExclusiveRows.short_poly.comp (snd C R))
  exact (ready.ite (optionSome C) (const none)).comp arms_poly

theorem setup_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => setup p.1 p.2) (encPair C D) P :=
  (GuardPrivate.catalog_poly.comp (ExclusiveChoice.labels_poly.comp (snd C D))).prod (fst C D)

theorem pairs_poly : ComputableInPolyTime pairs D (encList K) := by
  let q := encPair D V
  let one : ComputableInPolyTime (fun p : Demands × Scope => p.1.map (p.2,·)) q (encList K) :=
    mapWithInput (f := fun (p : Demands × Scope) ys => (p.2,ys)) (fst D V)
      ((fst q V).snd'.prod (snd q V))
  exact flatMapWithInput (f := fun (ds : Demands) xs => ds.map (xs,·)) (id' (encIn := D)) one

attribute [local irreducible] plan in
theorem proposal_poly : ComputableInPolyTime (fun p : Oracle × Scope × Scope => proposal p.1 p.2.1 p.2.2)
    Fm (encOption H) := by
  let key := snd A K
  let ticket := (key.snd'.comp (fst Fm C)).prod (snd Fm C)
  let out := optionMapWithInput (f := fun (p : Oracle × Scope × Scope) cs => (p.2.2,cs)) plan_poly ticket
  exact (beq key.fst' key.snd').ite (const none) out

attribute [local irreducible] GuardImplicationTable.build proposal pairs in
theorem select_poly : ComputableInPolyTime (fun p : Board × State => select p.1 p.2) J (encOption H) := by
  let init := fst P T
  let state := snd P T
  let oracle := GuardImplicationTable.build_poly.comp (listAppend' init.snd' state.fst')
  let q := encPair A D
  let ask := proposal_poly.comp ((fst q K).fst'.prod (snd q K))
  let scan := findSome_poly (encA := K) (encO := H)
    (offer := fun (p : Oracle × Demands) (xs,ys) => proposal p.1 xs ys)
    (pairs_poly.comp (snd A D)) (ask.of_enc_eq (fun ⟨_,_,_⟩ => rfl))
  exact scan.comp (oracle.prod state.snd')

theorem discard_poly : ComputableInPolyTime (fun p : Scope × Demands => discard p.1 p.2) (encPair V D) D :=
  filterWithInput (test := fun (p : Scope × Demands) xs => xs != p.1) (snd V D)
    (bool_not.comp (beq (snd (encPair V D) V) (fst (encPair V D) V).fst'))

attribute [local irreducible] absorb discard in
theorem install_poly : ComputableInPolyTime (fun p : (Board × State) × Ticket => install p.1.1 p.1.2 p.2)
    (encPair J H) T := by
  let args := fst J H
  let t := snd J H
  let stored := Relative.Feedback.absorb_poly.comp (args.fst'.fst'.prod (args.snd'.fst'.prod t.snd'))
  let pending := discard_poly.comp (t.fst'.prod args.snd'.snd')
  exact stored.prod pending

attribute [local irreducible] select install in
theorem step_poly : ComputableInPolyTime (fun p : Board × State => step p.1 p.2) J T :=
  optionElimWithInput (body := fun (p : Board × State) t => install p.1 p.2 t)
    select_poly (snd P T) install_poly

theorem round_bits (p : Board) (ds : Demands) (n : Nat) :
    (T ((step p)^[n] ([],ds))).length ≤ (T (p.1,ds)).length := by
  obtain ⟨store,waiting⟩ := round_shape p ds n
  rw [length_encPair,length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (length_encList_sublist R store)) 1)
    (length_encList_sublist V waiting)

attribute [local irreducible] step in
theorem close_poly : ComputableInPolyTime (fun p : Board × Demands => close p.1 p.2) Q T := by
  let ds := snd P D
  let envelope := ((fst P D).fst').prod ds
  exact iterateWith (par := Prod.fst) (step := step) (fst P D) ((length_list V).comp ds)
    ((const ([] : CNF Nat)).prod ds) step_poly envelope.polyBounded_length (fun p n _ => round_bits p.1 p.2 n)

attribute [local irreducible] setup close DemandSupport.settle in
theorem settleClosed_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => settleClosed p.1 p.2) (encPair C D) O := by
  let prepared := setup_poly.prod (snd C D)
  let input := (fst P D).prod close_poly
  let g := listAppend' (fst P T).snd' (snd P T).fst'
  let decision := DemandSupport.settle_poly.comp (g.prod (snd P T).snd')
  exact decision.comp (input.comp prepared)

attribute [local irreducible] settleClosed DemandSupport.close GuardImplicationTable.build in
theorem settle_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => settle p.1 p.2) (encPair C D) O := by
  let g := fst C D
  let before := (GuardImplicationTable.build_poly.comp g).prod (snd C D)
  exact settleClosed_poly.comp (g.prod (DemandSupport.close_poly.comp before))

theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × System => finish p.1 p.2)
    (encPair C encSystem) O :=
  ExclusiveRows.finishWith_poly (ending := settle) settle_poly

theorem run_poly : ComputableInPolyTime run encSystem O :=
  ExclusiveRows.runWith_poly (ending := settle) settle_poly

attribute [local irreducible] MixedMasks.forms run DemandSupport.verdict in
theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceCode O := by
  let attempt := run_poly.comp MixedMasks.forms_poly
  have full := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    attempt DemandSupport.verdict_poly ((optionSome B).comp (snd TraceCode B))
  apply full.of_enc_eq
  intro p
  unfold verdict
  simp only [Function.comp_apply]
  cases run (MixedMasks.forms p.1 p.2.1 p.2.2) <;> rfl

theorem solve_poly : ComputableInPolyTime solve encProblem O :=
  ExclusiveRows.solveWith_poly (ending := verdict) verdict_poly

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFunction

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveDemandFunction (q : Dominance.Input) : Option Bool :=
  ModThreeDense.MixedMasks.Relative.DemandFunction.solve (problem q)

theorem solveDemandFunction_exact {q : Dominance.Input} {b : Bool} (hit : solveDemandFunction q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Relative.DemandFunction.solve_exact hit).trans (problem_exact q)

theorem solveDemandFunction_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveDemandFunction (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveDemandFunction_exact hit).trans (Dominance.compile_exact cs)

theorem solveDemandFunction_poly : ComputableInPolyTime solveDemandFunction Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Relative.DemandFunction.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
