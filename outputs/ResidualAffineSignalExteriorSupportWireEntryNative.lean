import ResidualAffineSignalExteriorSupportWireEntry
import ResidualAffineSignalExteriorSupportWiresNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.WireEntry

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names localRows_poly outsideRows_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 7400
set_option maxHeartbeats 3500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev A := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev S := encPair C Es
private abbrev O := encOption B

private theorem row_poly : ComputableInPolyTime row M A :=
  (ComputableInPolyTime.headD (encA := A) (encL := encList A) ⟨[],false⟩).comp (fst (encList A) C)

private theorem orient_poly : ComputableInPolyTime orient R R := by
  let head := ComputableInPolyTime.headD (encA := L) (encL := R) (0,false)
  have reverse : ComputableInPolyTime (List.reverse : Clause Nat → Clause Nat) R R := by fun_prop
  exact head.snd'.ite reverse id'

private theorem endpoints_poly : ComputableInPolyTime endpoints R E := by
  let head := ComputableInPolyTime.headD (encA := L) (encL := R) (0,false)
  exact head.fst'.prod (head.comp (listTail L)).fst'

private theorem interior_poly : ComputableInPolyTime (fun s : State => (row s).vars) M V :=
  encAffineEquation_vars_polyTime N row_poly

private theorem rows_poly : ComputableInPolyTime rows M C :=
  (ComputableInPolyTime.map orient_poly).comp (localRows_poly.comp ((snd G C).prod interior_poly))

private theorem source_poly : ComputableInPolyTime source M S :=
  (outsideRows_poly.comp ((snd G C).prod interior_poly)).prod ((ComputableInPolyTime.map endpoints_poly).comp rows_poly)

private theorem compares_poly : ComputableInPolyTime compares (encPair V V) B := by
  let x := fst V V
  let y := snd V V
  let unique := beq ((AutarkyProfile.dedup_poly N).comp x) x
  let ctx := fst (encPair V V) N
  let z := snd (encPair V V) N
  let forward := allWithInput (test := fun (p : Names × Names) v => p.2.contains v) x (contains ctx.snd' z)
  let backward := allWithInput (test := fun (p : Names × Names) v => p.1.contains v) y (contains ctx.fst' z)
  exact bool_and' unique (bool_and' forward backward)

theorem recognize_poly : ComputableInPolyTime recognize M (encOption S) := by
  let one := beq (length_list_binary' (fst G C)) (const (encOut := N) 1)
  let odd := encAffineEquation_rhs_polyTime N row_poly
  let agrees := compares_poly.comp (interior_poly.prod (Wires.locals_poly.comp source_poly))
  let produced := (ComputableInPolyTime.map Wires.link_poly).comp source_poly.snd'
  let links := beq rows_poly produced
  exact (bool_and' one (bool_and' odd (bool_and' agrees links))).ite
    ((optionSome S).comp source_poly) (const none)

theorem run_poly : ComputableInPolyTime run M O :=
  (optionElimWithInput (body := fun (_ : State) q => Wires.solve q)
    recognize_poly (const none) (Wires.solve_poly.comp (snd M S))).of_enc_eq
      (fun s => by cases found : recognize s <;> simp [run,found])

theorem solve_poly (k rank : Nat) : ComputableInPolyTime (solve k rank) M O :=
  BinaryTorsoPath.Mixed.orElse_poly run_poly (OneSignal.solve_poly k rank)

theorem solveSignals_poly (k rank : Nat) :
    ComputableInPolyTime (solveSignals k rank) (encCNFOver (encList encNat)) O :=
  (solve_poly k rank).comp compile_poly

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.WireEntry
