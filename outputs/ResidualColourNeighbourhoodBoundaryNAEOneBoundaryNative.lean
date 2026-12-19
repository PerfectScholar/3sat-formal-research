import ResidualColourNeighbourhoodBoundaryNAEOneBoundaryRun
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath.Articulation (Query regions_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
open TwoTerminal (Names localRows_poly outsideRows_poly)
open SameScopeTrim (value value_poly)
open ClosedComponentSqueeze (assignments_poly)

set_option maxRecDepth 19800
set_option maxHeartbeats 5200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Q := encPair C N
private abbrev P := encPair C K
private abbrev Ks := encList K
private abbrev W := encList B
private abbrev O := encOption C

private theorem accepts_word_poly :
    ComputableInPolyTime (fun p : (Formula × Names) × List Bool =>
      (TwoTerminal.localRows p.1.1 p.1.2).evalNAE (value p.1.2 p.2))
      (encPair P W) B := by
  let a := fst (encPair P W) N
  let x := snd (encPair P W) N
  let eval := value_poly.comp ((a.fst'.snd'.prod a.snd').prod x)
  let body := localRows_poly.comp (fst P W)
  have pos := CNF.computableInPolyTime_eval (σ := fun p : (Formula × Names) × List Bool => value p.1.2 p.2) body eval
  have neg := CNF.computableInPolyTime_eval
    (σ := fun p : (Formula × Names) × List Bool => fun x => !(value p.1.2 p.2 x)) body (bool_not.comp eval)
  exact bool_and' pos neg

theorem arm_accepts_poly : ComputableInPolyTime armAccepts P B :=
  anyWithInput ((assignments_poly 8).comp (snd C K)) accepts_word_poly

theorem selected_poly : ComputableInPolyTime selected Q Ks := by
  have check : ComputableInPolyTime fits K B := unary_le' (length_list N) (const 8)
  exact (filter check).comp regions_poly

theorem inspect_poly : ComputableInPolyTime inspect Q O := by
  let input := encPair Q Ks
  let q := fst Q Ks
  let selected := snd Q Ks
  let inner := fst input K
  let region := snd input K
  have every := allWithInput (test := fun (p : Query × List Names) s => armAccepts (p.1.1,s))
    selected (arm_accepts_poly.comp (inner.fst'.fst'.prod region))
  let remaining := outsideRows_poly.comp (q.fst'.prod ((flatten N).comp selected))
  have result := every.ite ((optionSome C).comp remaining) (const (some [[]]))
  exact (((listIsEmpty' K).comp selected).ite (const none) result).comp (id'.prod selected_poly)

theorem peel_poly : ComputableInPolyTime peel C O :=
  findSome_poly (offer := fun f v => inspect (f,v))
    (CNF.computableInPolyTime_distinctVars N) inspect_poly

theorem advance_poly : ComputableInPolyTime advance C O := by
  have out := optionElimWithInput (body := fun (_ : Formula) g => some g) peel_poly
    ParityClosure.advance_poly ((optionSome C).comp (snd C C))
  exact out.of_enc_eq (fun f => by cases hit : peel f <;> simp [advance,hit])

theorem step_poly : ComputableInPolyTime step C C := by
  have code := optionElimWithInput (body := fun (_ : Formula) g => g) advance_poly id' (snd C C)
  exact code.of_enc_eq (fun f => by cases result : advance f <;> simp [step,result])

private theorem measure_poly : ComputableInPolyTime ParityClosure.measure C encUnary := by
  have size := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  exact (unary_add' (length_list R) size).of_enc_eq (fun f => by
    change encUnary (f.length + CNF.numVars f) = encUnary (f.length + (CNF.distinctVars f).length)
    rw [CNF.length_distinctVars])

theorem close_poly : ComputableInPolyTime close C C := by
  have n : PolyBounded (fun (f : Formula) => (C f).length) (fun f => (C f).length) := PolyBounded.self
  have cap : PolyBounded (fun (f : Formula) => (C f).length) FanoBoundary.storage :=
    n.add (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (PolyBounded.const 5))).mul n)
  have loop := iterateWith (step := fun (_ : Formula) g => step g) (id' (encIn := C))
    measure_poly id' (step_poly.comp (snd C C)) cap (fun f k _ => rounds_storage f k)
  exact loop.of_enc_eq (fun f => congrArg C (run_agrees (ParityClosure.measure f) f))

def solve (f : Formula) : Option Bool :=
  (FanoContract.solve (close f)).orElse (fun _ => ParityClosure.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases result : FanoContract.solve (close f) with
  | none => exact ParityClosure.solve_exact (by simpa [solve,result] using out)
  | some a => exact (FanoContract.solve_exact
      (result.trans (by simpa [solve,result] using out))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (out : ParityClosure.solve f = some b) : solve f = some b := by
  cases result : FanoContract.solve (close f) with
  | none => simpa [solve,result] using out
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((FanoContract.solve_exact result).trans (close_sat f)).trans (ParityClosure.solve_exact out).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (FanoContract.solve_poly.comp close_poly)
    ParityClosure.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : FanoContract.solve (close f) <;> simp [solve,h])

#print axioms arm_accepts_poly
#print axioms selected_poly
#print axioms inspect_poly
#print axioms peel_poly
#print axioms advance_poly
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary
