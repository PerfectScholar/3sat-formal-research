import ResidualColourNeighbourhoodBoundaryNAEParityAlternation

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (resources_encoded_size)
open ParityReach (encEdge encEdges)

set_option maxRecDepth 20000
set_option maxHeartbeats 4400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev P := encPair C encEdges
private abbrev O := encOption C

private theorem row_edges_poly : ComputableInPolyTime (fun r => (edge r).toList) R encEdges := by
  let head := listHeadDWithInput (id' (encIn := R)) (const (0,false))
  let next := head.comp (listTail L)
  let binary := beq (length_list L) (const (encOut := encUnary) 2)
  let equation := head.fst'.prod (next.fst'.prod (beq head.snd' next.snd'))
  exact (binary.ite (cons' equation (const [])) (const [])).of_enc_eq (fun r => by
    rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨z,rs⟩⟩⟩ <;> rfl)

theorem binary_edges_poly : ComputableInPolyTime binaryEdges C encEdges := by
  have scan := flatMapWithInput (f := fun (_ : Formula) r => (edge r).toList)
    id' (row_edges_poly.comp (snd C R))
  exact scan.of_enc_eq (fun f => by rw [binaryEdges,List.filterMap_eq_flatMap_toList])

theorem edges_poly : ComputableInPolyTime edges C encEdges :=
  listAppend' binary_edges_poly Quotient.edges_poly

theorem prepare_with_poly :
    ComputableInPolyTime (fun p : Formula × List ParityReach.Edge => prepareWith p.1 p.2) P C :=
  ((XORSAT.computableInPolyTime_solve.comp (Quotient.parity_system_poly.comp (snd C encEdges))).ite
    (normalize_poly.comp HornPair.quotientWith_poly) (const [[]]))

theorem prepare_poly : ComputableInPolyTime prepare C C := prepare_with_poly.comp (id'.prod edges_poly)

private theorem storage_poly : PolyBounded (fun (f : Formula) => (C f).length) FanoBoundary.storage := by
  have n : PolyBounded (fun (f : Formula) => (C f).length) (fun f => (C f).length) := PolyBounded.self
  exact n.add (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (PolyBounded.const 5))).mul n)

theorem site_sweep_poly : ComputableInPolyTime siteSweep C C := by
  let triple := encPair N (encPair N N)
  let site := encPair triple (encPair N triple)
  let packet := encPair site (encList B)
  have attempt : ComputableInPolyTime (fun p : Formula × FanoBoundary.Packet => applySite p.1 p.2)
      (encPair C packet) C :=
    FanoBoundary.admitted_poly.ite FanoBoundary.contract_poly (fst C packet)
  exact foldl' (step := applySite) FanoBoundary.candidates_poly id' attempt storage_poly
    (fun f i _ => resources_encoded_size (sweep_resources ((FanoBoundary.candidates f).take i) f))

private theorem from_site_poly :
    ComputableInPolyTime (fun f => if (siteSweep f).length < f.length then some (siteSweep f) else none) C O := by
  let before := fst C C
  let after := snd C C
  let shorter := unary_lt' ((length_list R).comp after) ((length_list R).comp before)
  let choose := shorter.ite ((optionSome C).comp after) (const none)
  exact (choose.comp (id'.prod site_sweep_poly)).of_enc_eq (fun _ => by simp)

theorem advance_poly : ComputableInPolyTime advance C O := by
  let es := snd C encEdges
  let empty := (listIsEmpty' encEdge).comp es
  let fromSite := from_site_poly.comp (fst C encEdges)
  exact (empty.ite fromSite ((optionSome C).comp prepare_with_poly)).comp (id'.prod edges_poly)

theorem step_poly : ComputableInPolyTime step C C := by
  have loop := optionElimWithInput (body := fun (_ : Formula) g => g) advance_poly id' (snd C C)
  exact loop.of_enc_eq (fun f => by cases hit : advance f <;> simp [step,hit])

private theorem measure_poly : ComputableInPolyTime measure C encUnary := by
  have labels := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  exact (unary_add' (length_list R) labels).of_enc_eq (fun f => by
    change encUnary (f.length + CNF.numVars f) = encUnary (f.length + (CNF.distinctVars f).length)
    rw [CNF.length_distinctVars])

theorem close_poly : ComputableInPolyTime close C C := by
  have loop := iterateWith (step := fun (_ : Formula) g => step g) (id' (encIn := C))
    measure_poly id' (step_poly.comp (snd C C)) storage_poly (fun f k _ => rounds_storage f k)
  exact loop.of_enc_eq (fun f => congrArg C (run_agrees (measure f) f))

def solve (f : Formula) : Option Bool :=
  (FanoContract.solve (close f)).orElse (fun _ => FanoBoundary.solve f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases result : FanoContract.solve (close f) with
  | none => exact FanoBoundary.solve_exact (by simpa [solve,result] using out)
  | some a => exact (FanoContract.solve_exact
      (result.trans (by simpa [solve,result] using out))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (out : FanoBoundary.solve f = some b) :
    solve f = some b := by
  cases result : FanoContract.solve (close f) with
  | none => simpa [solve,result] using out
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((FanoContract.solve_exact result).trans (close_sat f)).trans (FanoBoundary.solve_exact out).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (FanoContract.solve_poly.comp close_poly)
    FanoBoundary.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : FanoContract.solve (close f) <;> simp [solve,h])

#print axioms binary_edges_poly
#print axioms edges_poly
#print axioms prepare_poly
#print axioms site_sweep_poly
#print axioms advance_poly
#print axioms step_poly
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure
