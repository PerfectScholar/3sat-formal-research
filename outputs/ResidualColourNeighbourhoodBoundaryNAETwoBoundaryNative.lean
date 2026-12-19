import ResidualColourNeighbourhoodBoundaryNAETwoBoundarySchedule
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath.TwoCut (Pins Query regions_poly candidates_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
open TwoTerminal (Names localRows_poly outsideRows_poly)
open SameScopeTrim (value_poly)
open ClosedComponentSqueeze (assignments_poly)

set_option maxRecDepth 19800
set_option maxHeartbeats 6500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev W := encList B
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev S := encPair Q K
private abbrev D := encPair S W
private abbrev F := encPair Q Ks
private abbrev O := encOption C

private theorem word_poly (b : Bool) :
    ComputableInPolyTime (fun d : (Query × Names) × List Bool => word_accepts d.1.1 d.1.2 b d.2) D B := by
  let env := fst D N
  let v := snd D N
  let pin := env.fst'.fst'.snd'
  let ordinary := value_poly.comp ((env.fst'.snd'.prod env.snd').prod v)
  let read := (beq v pin.fst').ite (const false) ((beq v pin.snd').ite (const b) ordinary)
  let q := fst S W
  let rows := localRows_poly.comp (q.fst'.fst'.prod q.snd')
  have pos := CNF.computableInPolyTime_eval
    (σ := fun d : (Query × Names) × List Bool => assignment d.1.1.2 d.1.2 b d.2) rows read
  have neg := CNF.computableInPolyTime_eval
    (σ := fun d : (Query × Names) × List Bool => fun x => !(assignment d.1.1.2 d.1.2 b d.2 x))
    rows (bool_not.comp read)
  exact bool_and' pos neg

theorem arm_accepts_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Names => arm_accepts p.1 p.2 b) S B :=
  anyWithInput ((assignments_poly 8).comp (snd Q K)) (word_poly b)

theorem selected_poly : ComputableInPolyTime selected Q Ks := by
  have check : ComputableInPolyTime OneBoundary.fits K B := unary_le' (length_list N) (const 8)
  exact (filter check).comp regions_poly

private theorem permits_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × List Names => permits p.1 p.2 b) F B := by
  let ctx := fst F K
  exact allWithInput (test := fun (p : Query × List Names) s => arm_accepts p.1 s b)
    (snd Q Ks) ((arm_accepts_poly b).comp (ctx.fst'.prod (snd F K)))

private theorem boundary_poly :
    ComputableInPolyTime (fun p : Pins × (Bool × Bool) => boundaryRows p.1 p.2.1 p.2.2)
      (encPair E (encPair B B)) C := by
  let p := fst E (encPair B B)
  let bits := snd E (encPair B B)
  let row (b : Bool) : ComputableInPolyTime (fun q : Pins × (Bool × Bool) => [(q.1.1,true),(q.1.2,b)])
      (encPair E (encPair B B)) R :=
    cons' (p.fst'.prod (const true)) (cons' (p.snd'.prod (const b)) (const []))
  exact bits.fst'.ite
    (bits.snd'.ite (const []) (cons' (row false) (const [])))
    (bits.snd'.ite (cons' (row true) (const [])) (const [[]]))

theorem inspect_poly : ComputableInPolyTime inspect Q O := by
  let q := fst Q Ks
  let ns := snd Q Ks
  let mask := (permits_poly false).prod (permits_poly true)
  let patch := boundary_poly.comp (q.snd'.prod mask)
  let remaining := outsideRows_poly.comp (q.fst'.prod ((flatten N).comp ns))
  let out := (optionSome C).comp (listAppend' patch remaining)
  let skip := bool_or' (beq q.snd'.fst' q.snd'.snd') ((listIsEmpty' K).comp ns)
  exact (skip.ite (const none) out).comp (id'.prod selected_poly)

theorem pairs_poly : ComputableInPolyTime pairs C (encList E) := by
  have check : ComputableInPolyTime ordered E B := binary_lt' (fst N N) (snd N N)
  exact (filter check).comp candidates_poly

theorem peel_poly : ComputableInPolyTime peel C O :=
  findSome_poly (offer := fun f p => inspect (f,p)) pairs_poly inspect_poly

theorem advance_poly : ComputableInPolyTime advance C O := by
  have out := optionElimWithInput (body := fun (_ : Formula) g => some g) OneBoundary.advance_poly
    peel_poly ((optionSome C).comp (snd C C))
  exact out.of_enc_eq (fun f => by cases hit : OneBoundary.advance f <;> simp [advance,hit])

private theorem step_poly : ComputableInPolyTime step C C := by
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
  (FanoContract.solve (close f)).orElse (fun _ => OneBoundary.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases result : FanoContract.solve (close f) with
  | none => exact OneBoundary.solve_exact (by simpa [solve,result] using out)
  | some a => exact (FanoContract.solve_exact
      (result.trans (by simpa [solve,result] using out))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (out : OneBoundary.solve f = some b) : solve f = some b := by
  cases result : FanoContract.solve (close f) with
  | none => simpa [solve,result] using out
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((FanoContract.solve_exact result).trans (close_sat f)).trans (OneBoundary.solve_exact out).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (FanoContract.solve_poly.comp close_poly)
    OneBoundary.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : FanoContract.solve (close f) <;> simp [solve,h])

#print axioms arm_accepts_poly
#print axioms selected_poly
#print axioms inspect_poly
#print axioms pairs_poly
#print axioms peel_poly
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary
