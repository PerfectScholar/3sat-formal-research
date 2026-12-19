import ResidualGuardedLayerBankBranchComponentSolve
import ResidualGuardedLayerBankBranchConflictNative

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (localRows_poly touches)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)

set_option maxHeartbeats 1350000

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encodeBank
private abbrev Q := encodeQuery
private abbrev G := encList V
private abbrev I := encPair Q V
private abbrev T := encList O

theorem scopes_poly : ComputableInPolyTime scopes Q C :=
  listAppend' (fst C P) ((map (flatten L)).comp (snd C P))

theorem groups_poly : ComputableInPolyTime groups Q G :=
  ClosedComponentSqueeze.components_poly.comp scopes_poly

private theorem touches_poly : ComputableInPolyTime (fun p : Names × Clause Nat => touches p.1 p.2)
    (encPair V R) B := by
  let arg := encPair V R
  exact anyWithInput (snd V R) (contains (fst arg L).fst' (snd arg L).fst')

theorem part_poly : ComputableInPolyTime (fun p : Query × Names => part p.1 p.2) I Q := by
  let q := fst Q V
  let names := snd Q V
  have ext := localRows_poly.comp (q.fst'.prod names)
  have cover := touches_poly.comp ((fst I C).snd'.prod ((flatten L).comp (snd I C)))
  have plans := filterWithInput (test := fun (p : Query × Names) (g : Plan) => touches p.2 g.flatten) q.snd' cover
  exact ext.prod plans

theorem answers_poly (k : Nat) : ComputableInPolyTime (answers k) Q T :=
  mapWithInput (f := fun (q : Query) b => Board.run k (part q b)) groups_poly ((Board.run_poly k).comp part_poly)

private theorem meet_poly : ComputableInPolyTime meet T O := by
  have no := contains (id' (encIn := T)) (const (some false))
  have all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) id'
    (beq (snd T O) (const (some true)))
  exact no.ite (const (some false)) (all.ite (const (some true)) (const none))

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) Q O :=
  impossible_poly.ite (const (some false)) (meet_poly.comp (answers_poly k))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Q O :=
  (run_poly k).comp normalize_poly

theorem checked_poly (k : Nat) : ComputableInPolyTime (checked k) (encPair C Q) O :=
  (beq (fst C Q) (source_poly.comp (snd C Q))).ite ((solve_poly k).comp (snd C Q)) (const none)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components
