import ResidualAffineCoverTwoCutsLearning
import ResidualAffineCoverTwoCutsEntry
import ResidualUniqueAutarky

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open AffineCoverTwoCuts (Answer cut cell repeats)
open DistinctSupports (support_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift shift_good encode_sat shift_poly)

set_option maxRecDepth 14300
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev Qe := encPair Q E
private abbrev Pair := encPair Qe E
private abbrev C := encPair Qe Q
private abbrev F := encPair C E
private abbrev A := encPair Q G
private abbrev O := encOption encBool

theorem keys_poly : ComputableInPolyTime keys Q G := by
  have signsCode : ComputableInPolyTime signs E G := cons' id' (cons' AffineWidthTwo.negate_poly (const []))
  have variants : ComputableInPolyTime (fun (q : Query) => (directions q).flatMap signs) Q G :=
    flatMapWithInput (f := fun (_ : Query) e => signs e) directions_poly (signsCode.comp (snd Q E))
  exact (AutarkyProfile.dedup_poly E).comp variants

theorem cell_poly :
    ComputableInPolyTime (fun p : (Query × Eqn) × Eqn => cell p.1.1 p.1.2 p.2) Pair Q :=
  cut_poly.comp ((cut_poly.comp (fst Qe E)).prod (snd Qe E))

theorem repeats_poly :
    ComputableInPolyTime (fun p : (Query × Eqn) × Eqn => repeats p.1.1 p.1.2 p.2) Pair encBool := by
  let ctx := encPair Pair G
  let board := (cell_poly.comp (fst Pair G)).fst'
  let implies := AffineWidthTwo.implies_poly.comp ((board.comp (fst ctx E)).prod (snd ctx E))
  have all : ComputableInPolyTime
      (fun (p : ((Query × Eqn) × Eqn) × Equations) =>
        p.2.all fun r => AffineWidthTwo.implies ((cell p.1.1.1 p.1.1.2 p.1.2).1,r)) ctx encBool :=
    allWithInput (snd Pair G) implies
  exact anyWithInput (test := fun (p : (Query × Eqn) × Eqn) d =>
    d.all fun r => AffineWidthTwo.implies ((cell p.1.1 p.1.2 p.2).1,r)) (fst Qe E).fst'.snd' all

theorem ready_poly : ComputableInPolyTime (fun p : Cached × Eqn => ready p.1 p.2) F encBool := by
  let src := (fst C E).fst'.prod (snd C E)
  let firstClosure := (fst C E).snd'
  let further := cut_poly.comp (firstClosure.prod (snd C E))
  let live := XORSAT.computableInPolyTime_solve.comp (cell_poly.comp src).fst'
  let fresh := bool_not.comp (repeats_poly.comp src)
  let refuted := beq (ask_poly.comp further) (const (some false))
  exact bool_and' (bool_and' live fresh) refuted

theorem collect_poly : ComputableInPolyTime (fun p : Cached × Eqn => collect p.1 p.2) F D := by
  let e := (fst C E).fst'.snd'
  let f := snd C E
  let guard := cons' f (cons' e (const []))
  exact ready_poly.ite (cons' guard (const [])) (const [])

attribute [local irreducible] collect in
theorem withFirst_poly :
    ComputableInPolyTime (fun p : (Query × Equations) × Eqn => withFirst p.1 p.2) (encPair A E) D := by
  have packed : ComputableInPolyTime
      (fun p : (Query × Equations) × Eqn =>
        (((p.1.1,p.2),AffineCoverClosure.close (cut p.1.1 p.2)),p.1.2))
      (encPair A E) (encPair C G) := by
    let face := (fst A E).fst'.prod (snd A E)
    exact (face.prod (AffineCoverClosure.close_poly.comp (cut_poly.comp face))).prod (fst A E).snd'
  let passed := fst (encPair C G) E
  let data := collect_poly.comp (passed.fst'.prod (snd (encPair C G) E))
  have loop : ComputableInPolyTime (fun p : Cached × Equations => p.2.flatMap (collect p.1)) (encPair C G) D :=
    flatMapWithInput (f := fun (p : Cached × Equations) f => collect p.1 f) (snd C G) data
  unfold withFirst
  exact loop.comp packed

theorem learn_poly : ComputableInPolyTime learn Q D := by
  let scan := flatMapWithInput (f := withFirst) (snd Q G) withFirst_poly
  exact (AutarkyProfile.dedup_poly G).comp (scan.comp (id'.prod keys_poly))

theorem augment_poly : ComputableInPolyTime augment Q Q :=
  (fst G D).prod (listAppend' (snd G D) learn_poly)

theorem runLearned_poly : ComputableInPolyTime runLearned Q O :=
  AffineCoverGrouped.Saturation.run_poly.comp augment_poly

theorem continue_poly : ComputableInPolyTime continueWith Q O := by
  let program := optionElimWithInput (body := fun (_ : Query) b => some b)
    fallback_poly runLearned_poly ((optionSome encBool).comp (snd Q encBool))
  exact program.of_enc_eq (fun q => by cases h : AffineCoverTwoCuts.fallback q <;> simp [continueWith,h])

theorem run_poly : ComputableInPolyTime run Q O :=
  continue_poly.comp AffineCoverGrouped.Saturation.close_poly

def runCNF (f : CNF Nat) : Answer :=
  if EUThreeSAT.syntaxCheck f then
    run (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f))
  else none

theorem runCNF_exact {f : CNF Nat} {bit : Bool} (hit : runCNF f = some bit) :
    bit = true ↔ f.Satisfiable := by
  unfold runCNF at hit
  split at hit
  · rename_i well
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp well
    have good := shift_good shape
    have nz : AffineCoverGuard.Linear.Nonzero (shift f) := by
      intro c hc zero
      obtain ⟨l,used,eq⟩ := support_mem.mp zero
      have accepted := List.all_eq_true.mp (good.2 c hc) l used
      simp [eq] at accepted
    have compiled := exists_congr (AffineCoverGuard.Restriction.ScopePair.Shared.compile_exact good.1 nz)
    have meaning : AffineCoverLeaf.SAT (AffineCoverGuard.Linear.query (shift f)) ↔ f.Satisfiable := by
      rw [← encode_sat shape]
      simp [AffineCoverGuard.Linear.query,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
    exact (run_correct _ _ hit).trans (compiled.trans meaning)
  · contradiction

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF O :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (run_poly.comp (AffineCoverGuard.Restriction.ScopePair.Shared.compile_poly.comp shift_poly)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning

