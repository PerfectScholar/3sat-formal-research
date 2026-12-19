import ResidualAffineSignalExteriorSupportWires
import ResidualAffineSignalExteriorOneSignalNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (coloring_poly)
open BinaryFrameMonomials (center_poly)

set_option maxRecDepth 7400
set_option maxHeartbeats 3800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Q := encPair C V

theorem pairs_poly : ComputableInPolyTime pairs V Es := by
  let arg := fst (encPair V N) N
  let y := snd (encPair V N) N
  let larger := filterWithInput (test := fun (q : Names × Nat) y => decide (q.2 < y))
    (fst V N) (binary_lt' arg.snd' y)
  let row := mapWithInput (f := fun (q : Names × Nat) y => (q.2,y)) larger (arg.snd'.prod y)
  exact flatMapWithInput (f := fun (ns : Names) x => (ns.filter fun y => decide (x < y)).map (x,·)) id' row

theorem coexists_poly : ComputableInPolyTime coexists (encPair C E) B := by
  let e := snd C E
  let pins := cons' (e.fst'.prod (const (encOut := B) true))
    (cons' (e.snd'.prod (const (encOut := B) true)) (const (encOut := R) []))
  exact ProjectedPins.viable_poly.comp ((fst C E).prod pins)

theorem edges_poly : ComputableInPolyTime edges Q Es := by
  let arg := fst Q E
  let entry := snd Q E
  let list := pairs_poly.comp (snd C V)
  exact filterWithInput (test := fun (q : Boundary) e => coexists (q.1,e)) list
    (coexists_poly.comp (arg.fst'.prod entry))

theorem partition_poly : ComputableInPolyTime partition Q (encOption V) := by
  let graph := coloring_poly.comp edges_poly
  let yes := (optionSome V).comp (center_poly.comp graph)
  exact (TwoSAT.computableInPolyTime_solve.comp graph).ite yes (const none)

namespace Wires

private abbrev S := encPair C Es
private abbrev A := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption B
private abbrev P := encPair E (encPair V V)

theorem locals_poly : ComputableInPolyTime locals S V :=
  (ComputableInPolyTime.map (fst N N)).comp (snd C Es)

theorem boundary_poly : ComputableInPolyTime boundary S V :=
  (AutarkyProfile.dedup_poly N).comp ((ComputableInPolyTime.map (snd N N)).comp (snd C Es))

theorem link_poly : ComputableInPolyTime link E R :=
  cons' ((fst N N).prod (const (encOut := B) false))
    (cons' ((snd N N).prod (const (encOut := B) true)) (const []))

theorem input_poly : ComputableInPolyTime input S M := by
  let odd := encAffineEquation_mk_polyTime N locals_poly (const true)
  let affine := cons' odd (const (encOut := G) [])
  let links := (ComputableInPolyTime.map link_poly).comp (snd C Es)
  exact affine.prod (listAppend' (fst C Es) links)

theorem ready_poly : ComputableInPolyTime ready S B := by
  let src := locals_poly
  let thin := ExteriorPeel.fits_poly.comp (fst C Es)
  let unique := beq ((AutarkyProfile.dedup_poly N).comp src) src
  let enough := binary_le' (const (encOut := N) 2) (length_list_binary' src)
  let arg := fst S N
  let v := snd S N
  let base := bool_not.comp (contains (SAT.computableInPolyTime_vars.comp arg.fst') v)
  let ns := bool_not.comp (contains (boundary_poly.comp arg) v)
  let off := allWithInput (test := fun (q : Source) x => !q.1.vars.contains x && !(boundary q).contains x)
    src (bool_and' base ns)
  exact bool_and' thin (bool_and' unique (bool_and' enough off))

private theorem left_poly : ComputableInPolyTime left (encPair V V) V := by
  let ctx := fst (encPair V V) N
  exact filterWithInput (test := fun (q : Names × Names) v => !q.2.contains v) (fst V V)
    (bool_not.comp (contains ctx.snd' (snd (encPair V V) N)))

private theorem right_poly : ComputableInPolyTime right (encPair V V) V := by
  let ctx := fst (encPair V V) N
  exact filterWithInput (test := fun (q : Names × Names) v => q.2.contains v) (fst V V)
    (contains ctx.snd' (snd (encPair V V) N))

theorem emit_poly : ComputableInPolyTime emit P M := by
  let pair := fst E (encPair V V)
  let ns := snd E (encPair V V)
  let eq1 := encAffineEquation_mk_polyTime N (cons' pair.fst' ns.fst') (const false)
  let eq2 := encAffineEquation_mk_polyTime N (cons' pair.snd' ns.snd') (const false)
  let row := cons' (pair.fst'.prod (const (encOut := B) true))
    (cons' (pair.snd'.prod (const (encOut := B) true)) (const (encOut := R) []))
  exact (cons' eq1 (cons' eq2 (const (encOut := G) []))).prod (cons' row (const (encOut := C) []))

theorem packet_poly : ComputableInPolyTime packet P M := by
  let ns := snd E (encPair V V)
  exact emit_poly.comp ((fst E (encPair V V)).prod ((left_poly.comp ns).prod (right_poly.comp ns)))

theorem signals_poly : ComputableInPolyTime signals S E := by
  let head := ComputableInPolyTime.headD (encA := N) (encL := V) 0
  exact (head.comp locals_poly).prod (head.comp ((listTail N).comp locals_poly))

theorem contract_poly : ComputableInPolyTime contract (encPair S V) M := by
  let q := fst S V
  let p := packet_poly.comp ((signals_poly.comp q).prod ((boundary_poly.comp q).prod (snd S V)))
  exact p.fst'.prod (listAppend' q.fst' p.snd')

theorem compile_poly : ComputableInPolyTime compile S (encOption M) := by
  let split := partition_poly.comp ((fst C Es).prod boundary_poly)
  exact ready_poly.ite (optionMapWithInput (f := fun q side => contract (q,side)) split contract_poly) (const none)

theorem solve_poly : ComputableInPolyTime solve S O := by
  let finish := (AffineRelativeBasis.solveRank_poly 2).comp (snd S M)
  exact (optionElimWithInput (body := fun (_ : Source) g => AffineRelativeBasis.solveRank 2 g)
    compile_poly (const none) finish).of_enc_eq (fun q => by cases found : compile q <;> simp [solve,found])

end Wires
end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour
