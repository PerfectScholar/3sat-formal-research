import ResidualAffinePositiveWitnessDefects

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encSystem encEqn)
open CanonicalResidual.PinSummary.MomentBall (selections_poly)
open Conditioned.Shared.Absorbed.PrivateGroupProjection (image_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev S := encList K
private abbrev M := encList S
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev P := encPair G M

private theorem read_poly : ComputableInPolyTime
    (fun p : Names × Nat => assignment p.1 p.2) (encPair K N) B :=
  bool_not.comp (contains (fst K N) (snd K N))

private theorem row_poly : ComputableInPolyTime
    (fun p : Names × Eqn => (p.2.vars.map (assignment p.1)).sum == p.2.rhs) (encPair K E) B := by
  let row := snd K E
  let env := fst (encPair K E) N
  let name := snd (encPair K E) N
  let values := mapWithInput (f := fun (p : Names × Eqn) v => assignment p.1 v)
    (encAffineEquation_vars_polyTime N row) (read_poly.comp (env.fst'.prod name))
  exact beq (ColourApexFold.SignedPairs.sum_bool_poly.comp values)
    (encAffineEquation_rhs_polyTime N row)

private theorem term_poly : ComputableInPolyTime
    (fun p : Names × Names => p.2.all (assignment p.1)) (encPair K K) B :=
  allWithInput (test := fun (p : Names × Names) v => assignment p.1 v)
    (snd K K) (read_poly.comp ((fst (encPair K K) N).fst'.prod (snd (encPair K K) N)))

private theorem menu_poly : ComputableInPolyTime
    (fun p : Names × List Names => p.2.any fun term => term.all (assignment p.1)) (encPair K S) B :=
  anyWithInput (test := fun (p : Names × List Names) term => term.all (assignment p.1))
    (snd K S) (term_poly.comp ((fst (encPair K S) K).fst'.prod (snd (encPair K S) K)))

theorem check_poly : ComputableInPolyTime (fun p : Problem × Names => check p.1 p.2) (encPair P K) B := by
  let D := encPair P K
  let rows := allWithInput (test := fun (p : Problem × Names) (e : Eqn) =>
    (e.vars.map (assignment p.2)).sum == e.rhs)
    (fst P K).fst' (row_poly.comp ((fst D E).snd'.prod (snd D E)))
  let menus := allWithInput (test := fun (p : Problem × Names) (menu : List Names) =>
    menu.any fun term => term.all (assignment p.2))
    (fst P K).snd' (menu_poly.comp ((fst D S).snd'.prod (snd D S)))
  exact bool_and' rows menus

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) P (encOption B) := by
  let board := fst G M
  let within := unary_le' ((length_list E).comp board) (const (encOut := encUnary) cap)
  let candidates := (selections_poly cap).comp (AffineRows.labels_poly.comp board)
  let search := anyWithInput (test := check) candidates check_poly
  exact (within.ite ((optionSome B).comp search) (const none)).of_enc_eq (fun p => by simp [solve])

theorem prepare_poly : ComputableInPolyTime prepare P P := by
  let names := ((flatten N).comp (flatten K)).comp (snd G M)
  let board := image_poly.comp ((fst G M).prod names)
  let basis := AffineRelativeBasis.select_poly.comp ((const (encOut := G) []).prod board)
  exact basis.prod (snd G M)

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) P (encOption B) :=
  (XORSAT.computableInPolyTime_solve.comp (fst G M)).ite
    ((solve_poly cap).comp prepare_poly) (const (some false))

end CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects
