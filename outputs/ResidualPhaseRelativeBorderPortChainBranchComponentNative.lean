import ResidualPhaseRelativeBorderPortChainBranchComponentSolve
import ResidualPhaseRelativeBorderPortChainExchangeBranchNative
import ResidualPhaseComponentWidthNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable)

private abbrev V := encNat
private abbrev D := encList V
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev P := encPair E D
private abbrev O := encOption encBool

set_option maxHeartbeats 1200000

theorem zones_poly : ComputableInPolyTime zones E (encList D) :=
  Component.zones_poly.comp (Cslib.Complexity.CSP.computableInPolyTime_varCNF encTable V)

theorem part_poly : ComputableInPolyTime (fun p : Tables × Names => part p.1 p.2) P E := by
  let entry := snd P C
  let names := (fst P C).snd'
  have first := listHeadDWithInput (encConstraint_scope_polyTime entry) (const 0)
  exact filterWithInput (test := fun (p : Tables × Names) c => p.2.contains (seed c))
    (fst E D) (contains names first)

theorem parts_poly : ComputableInPolyTime parts E (encList E) :=
  mapWithInput (f := part) zones_poly part_poly

theorem runPart_poly : ComputableInPolyTime runPart E O := by
  have context := (id' (encIn := E)).prod selected_poly
  have pass := within_poly.comp context
  have answer := (optionSome encBool).comp (search_poly.comp context)
  exact pass.ite answer (const none)

theorem settle_poly : ComputableInPolyTime settle (encList O) O := by
  let input := encList O
  have rejected := contains (id' (encIn := input)) (const (some false))
  have accepted := allWithInput (test := fun (_ : List (Option Bool)) (b : Option Bool) => b==some true)
    (id' (encIn := input)) (beq (snd input O) (const (some true)))
  exact rejected.ite (const (some false)) (accepted.ite (const (some true)) (const none))

theorem runParts_poly : ComputableInPolyTime runParts E O :=
  settle_poly.comp ((map runPart_poly).comp parts_poly)

theorem solve_poly : ComputableInPolyTime solve encodeNet O := by
  have f := ParityLift.lift_poly.comp tables_poly
  have checked := (capCheck_poly.comp f).ite (runParts_poly.comp f) (const none)
  exact narrow_poly.ite checked (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components
