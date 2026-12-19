import ResidualFanoRectangleCompose

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Compose

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.HullSplit (meet)
open SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (pieces_poly)
open BinaryTorsoPath
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either either_poly)

set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev NN := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev OO := encList O
private abbrev R := BatchBinary.encRow
private abbrev CC := encList C
private abbrev D := encPair N (encPair C CC)
private abbrev Q := encPair C N
private abbrev H := encPair D C

theorem localSolve_poly : ComputableInPolyTime localSolve C O := by
  have guard : ComputableInPolyTime ProjectionWidth.HullSplit.binary C B :=
    computableInPolyTime_all_length_le 2
  have binary := (optionSome B).comp TwoSAT.computableInPolyTime_solve
  exact guard.ite binary Auto.run_poly

theorem independent_poly : ComputableInPolyTime independent C O := by
  have empty := contains (id' (encIn := C)) (const (encOut := R) ([] : Clause Nat))
  have work := (map (localSolve_poly.comp (snd NN C))).comp pieces_poly
  exact empty.ite (const (some false)) (Mixed.meet_poly.comp work)

theorem preparePort_poly : ComputableInPolyTime preparePort Q D :=
  (snd C N).prod (Articulation.guard_poly.prod Articulation.arms_poly)

theorem branch_poly (b : Bool) : ComputableInPolyTime (branch · b) D O := by
  have eligible : ComputableInPolyTime (fun p : PortData => p.2.1.eval (fun _ => b)) D B :=
    CNF.computableInPolyTime_eval (snd N (encPair C CC)).fst' (const b)
  let name := (fst D C).fst'
  let literal := name.prod (const b (encOut := B))
  have pin : ComputableInPolyTime (fun q : PortData × CNF Nat =>
      Articulation.withValue (q.2,q.1.1) b) H C :=
    cons' (cons' literal (const ([] : Clause Nat))) (snd D C)
  have answers := mapWithInput (f := fun (p : PortData) f => localSolve (Articulation.withValue (f,p.1) b))
    (snd N (encPair C CC)).snd' (localSolve_poly.comp pin)
  exact eligible.ite (Mixed.meet_poly.comp answers) (const (some false))

theorem port_poly : ComputableInPolyTime port Q O :=
  (either_poly.comp (cons' (branch_poly false) (cons' (branch_poly true) (const [])))).comp preparePort_poly

theorem selected_poly : ComputableInPolyTime selected C (encOption N) :=
  findWithInput (test := fun f v => (port (f,v)).isSome)
    (CNF.computableInPolyTime_distinctVars N) (optionIsSome port_poly)

theorem scan_poly : ComputableInPolyTime scan C O :=
  optionElimWithInput (body := fun f x => port (f,x)) selected_poly (const none) port_poly

theorem run_poly : ComputableInPolyTime run C O := by
  let returnSome := (optionSome B).comp (snd C B)
  have after := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) Auto.run_poly scan_poly returnSome
  have full := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) independent_poly after returnSome
  exact full.of_enc_eq (fun f => by cases a : independent f <;> cases b : Auto.run f <;> simp [run,a,b])

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Compose
