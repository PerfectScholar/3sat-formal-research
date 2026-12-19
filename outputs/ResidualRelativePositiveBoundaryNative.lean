import ResidualRelativePositiveBoundary
import ResidualWideRelativeReportEliminationNative

namespace CanonicalResidual.RelativePositiveBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PositiveBoundary (Packets names names_poly)
open SameScopeTrim (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open WideRelativeCompletion.ReportElimination (check_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encOracle
private abbrev NP := encPair Ns Ns
private abbrev IN := encPair I Ns
private abbrev Setup := encPair IN Ps
private abbrev OP := encOption Ps
private abbrev OC := encOption C

set_option maxHeartbeats 1600000

private theorem units_poly : ComputableInPolyTime units Ns R :=
  map (id'.prod (const (encOut := B) true))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem pins_poly : ComputableInPolyTime (fun q : Names × Names => pins q.1 q.2) NP R := by
  let v := snd NP N
  let bit := contains (fst NP N).snd' v
  exact mapWithInput (f := fun (q : Names × Names) n => (n,PositiveBoundary.corner q.2 n))
    (fst Ns Ns) (v.prod bit)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem feasible_poly : ComputableInPolyTime (fun q : Oracle × Packets => feasible q.1 q.2)
    (encPair I Ps) Ps := by
  let Q := encPair I Ps
  let tag := (fst Q Ns).fst'.prod (units_poly.comp (snd Q Ns))
  exact filterWithInput (test := fun (q : Oracle × Packets) p => ProjectedPins.Shared.check q.1 (units p))
    (snd I Ps) (check_poly.comp tag)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem least_poly : ComputableInPolyTime (fun q : (Oracle × Names) × Names => least q.1.1 q.1.2 q.2)
    (encPair IN Ns) Ns := by
  let Q := encPair IN Ns
  let input := fst Q N
  let v := snd Q N
  let lit := v.prod (const (encOut := B) false)
  let ps := cons' lit (units_poly.comp input.snd')
  let tag := input.fst'.fst'.prod ps
  exact filterWithInput
    (test := fun (q : (Oracle × Names) × Names) v => !ProjectedPins.Shared.check q.1.1 ((v,false)::units q.2))
    (fst IN Ns).snd' (bool_not.comp (check_poly.comp tag))

attribute [local irreducible] ComputableInPolyTime encPair encList feasible least in
private theorem minima_poly : ComputableInPolyTime (fun q : (Oracle × Names) × Packets =>
    minima q.1.1 q.1.2 q.2) Setup Ps := by
  let get : ComputableInPolyTime (fun q : (Oracle × Names) × Packets => feasible q.1.1 q.2) Setup Ps :=
    feasible_poly.comp ((fst IN Ps).fst'.prod (snd IN Ps))
  let one := least_poly.comp ((fst Setup Ns).fst'.prod (snd Setup Ns))
  exact mapWithInput (f := fun (q : (Oracle × Names) × Packets) p => least q.1.1 q.1.2 p) get one

attribute [local irreducible] ComputableInPolyTime encPair encList pins minima ProjectedPins.Shared.check in
private theorem normalize_with_poly : ComputableInPolyTime (fun q : (Oracle × Names) × Packets =>
    normalizeWith q.1.1 q.1.2 q.2) Setup OP := by
  let dat := fst Setup Ns
  let tag := dat.fst'.fst'.prod (pins_poly.comp (dat.fst'.snd'.prod (snd Setup Ns)))
  let good : ComputableInPolyTime (fun q : (Oracle × Names) × Packets =>
      q.2.all (fun p => ProjectedPins.Shared.check q.1.1 (pins q.1.2 p))) Setup B := allWithInput
    (test := fun (q : (Oracle × Names) × Packets) p => ProjectedPins.Shared.check q.1.1 (pins q.1.2 p))
    (snd IN Ps) (check_poly.comp tag)
  let result := good.ite ((optionSome Ps).comp (snd IN Ps)) (const (encOut := OP) none)
  exact result.comp ((fst IN Ps).prod minima_poly)

attribute [local irreducible] ComputableInPolyTime encPair encList build names normalizeWith in
theorem normalize_poly : ComputableInPolyTime (fun q : CNF Nat × Packets => normalize q.1 q.2)
    (encPair C Ps) OP := by
  let src := snd C Ps
  exact normalize_with_poly.comp (((build_poly.comp (fst C Ps)).prod (names_poly.comp src)).prod src)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem compile_poly : ComputableInPolyTime (fun q : CNF Nat × Packets => compile q.1 q.2)
    (encPair C Ps) OC :=
  (optionElimWithInput (body := fun (_ : CNF Nat × Packets) qs => PositiveBoundary.compile qs)
    normalize_poly (const (encOut := OC) none)
    (PositiveBoundary.compile_poly.comp (snd (encPair C Ps) Ps))).of_enc_eq
    (fun q => by unfold compile; cases normalize q.1 q.2 <;> rfl)

end CanonicalResidual.RelativePositiveBoundary
