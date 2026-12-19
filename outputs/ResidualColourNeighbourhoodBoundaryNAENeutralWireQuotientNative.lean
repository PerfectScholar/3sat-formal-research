import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotient
import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceSolve

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (Edge encEdge encEdges)
open CanonicalResidual.LiteralSelector.NAEMotif (sameRow sameRow_poly neg neg_poly)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery

set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev T := encPair L (encPair L L)
private abbrev Ts := encList T
private abbrev Q := encPair C T

theorem views_poly : ComputableInPolyTime views R Ts := by
  let tail := listTail L
  let head := listHeadDWithInput (id' (encIn := R)) (const (0,false))
  let u := head
  let v := head.comp tail
  let z := head.comp (tail.comp tail)
  let p := u.prod (v.prod z)
  let q := v.prod (z.prod u)
  let r := z.prod (u.prod v)
  let choose := beq (length_list L) (const (encOut := encUnary) 3)
  exact (choose.ite (cons' p (cons' q (cons' r (const (encOut := Ts) [])))) (const [])).of_enc_eq
    (fun r => by rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,t⟩⟩⟩⟩ <;> rfl)

private theorem mate_row_poly : ComputableInPolyTime mateRow T R := by
  let u := fst L (encPair L L)
  let v := (snd L (encPair L L)).fst'
  let z := (snd L (encPair L L)).snd'
  exact cons' u (cons' v (cons' (neg_poly.comp z) (const [])))

theorem has_match_poly : ComputableInPolyTime (fun p : Formula × Row => hasMatch p.1 p.2) (encPair C R) B := by
  let ctx := fst (encPair C R) R
  let row := snd (encPair C R) R
  let target := ctx.snd'
  let plain := sameRow_poly.comp (row.prod target)
  let flip := sameRow_poly.comp (row.prod ((map neg_poly).comp target))
  exact anyWithInput (test := fun (p : Formula × Row) s => sameRow s p.2 || sameRow s (p.2.map neg))
    (fst C R) (bool_or' plain flip)

private theorem offer_poly : ComputableInPolyTime (fun p : Formula × Triple => offer p.1 p.2) Q B := by
  let t := snd C T
  let diff := bool_not.comp (beq t.fst'.fst' t.snd'.fst'.fst')
  exact bool_and' diff (has_match_poly.comp ((fst C T).prod (mate_row_poly.comp t)))

private theorem to_edge_poly : ComputableInPolyTime toEdge T encEdge := by
  let u := fst L (encPair L L)
  let v := (snd L (encPair L L)).fst'
  exact u.fst'.prod (v.fst'.prod (beq u.snd' v.snd'))

theorem edges_poly : ComputableInPolyTime edges C encEdges := by
  let all := flatMapWithInput (f := fun (_ : Formula) r => views r) id' (views_poly.comp (snd C R))
  let accepted := filterWithInput (test := fun f t => offer f t) all offer_poly
  exact (AutarkyProfile.dedup_poly encEdge).comp ((map to_edge_poly).comp accepted)

theorem parity_system_poly : ComputableInPolyTime paritySystem encEdges XORSAT.encoding := by
  let u := fst N (encPair N B)
  let vp := snd N (encPair N B)
  let names := cons' u (cons' vp.fst' (const []))
  exact map (encAffineEquation_mk_polyTime N names vp.snd')

theorem consistent_poly : ComputableInPolyTime consistent C B :=
  XORSAT.computableInPolyTime_solve.comp (parity_system_poly.comp edges_poly)

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  let known := snd C encEdges
  let guard := XORSAT.computableInPolyTime_solve.comp (parity_system_poly.comp known)
  let result := normalize_poly.comp HornPair.quotientWith_poly
  exact ((guard.ite result (const [[]])).comp (id'.prod edges_poly)).of_enc_eq (fun f => rfl)

def solve (f : Formula) : Option Bool :=
  (LowDegreeSolver.solveLow (prepare f)).orElse (fun _ => LowDegreeSolver.solveLow f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.NAESatisfiable := by
  cases after : LowDegreeSolver.solveLow (prepare f) with
  | none => exact LowDegreeSolver.solve_low_exact (by simpa [solve,after] using out)
  | some a =>
    exact (LowDegreeSolver.solve_low_exact (after.trans (by simpa [solve,after] using out))).trans (prepare_sat f)

theorem solve_retains {f : Formula} {b : Bool} (prior : LowDegreeSolver.solveLow f = some b) :
    solve f = some b := by
  cases after : LowDegreeSolver.solveLow (prepare f) with
  | none => simpa [solve,after] using prior
  | some a =>
    have same : (a = true) ↔ b = true := ((LowDegreeSolver.solve_low_exact after).trans
      (prepare_sat f)).trans (LowDegreeSolver.solve_low_exact prior).symm
    cases a <;> cases b <;> simp_all [solve]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (LowDegreeSolver.solve_low_poly.comp prepare_poly)
    LowDegreeSolver.solve_low_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : LowDegreeSolver.solveLow (prepare f) <;> simp [solve,h])

#print axioms edges_poly
#print axioms prepare_poly
#print axioms solve_exact
#print axioms solve_retains
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient
