import ResidualContextGroundSharedPruning

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev T := encPair R E
private abbrev Ts := encList T
private abbrev Bs := encList B
private abbrev Oracle := GuardImplicationTable.encOracle
private abbrev P := encPair C Oracle

set_option maxHeartbeats 1200000
attribute [local irreducible] Relaxation.attempt Relaxation.solveCNF Raw.decode
  GuardImplicationTable.build ContextGround.ambient AffineSharedElimination.run

theorem ternary_poly : ComputableInPolyTime ternary R B :=
  decide_eq' (length_list L) (const (encOut := encUnary) 3)

private theorem slot_poly (i : Nat) : ComputableInPolyTime (fun r => slot r i) R L :=
  (headD (encA := L) (encL := R) (0,false)).comp (listDropWithInput id' (const (encOut := encUnary) i))

theorem short_subrows_poly : ComputableInPolyTime shortSubrows R C := by
  let x := slot_poly 0
  let y := slot_poly 1
  let z := slot_poly 2
  let nil := const (encIn := R) (encOut := R) []
  let endList := const (encIn := R) (encOut := C) []
  let one {m : Clause Nat → Literal Nat} (h : ComputableInPolyTime m R L) := cons' h nil
  exact cons' nil (cons' (one x) (cons' (one y) (cons' (one z)
    (cons' (cons' x (one y)) (cons' (cons' x (one z)) (cons' (cons' y (one z)) endList))))))

theorem separation_poly : ComputableInPolyTime separation R E := by
  let bit := bool_not.comp ((snd R L).snd')
  let bits := mapToBitsWithInput (f := fun (_ : Clause Nat) (l : Literal Nat) => !l.2) id' bit
  let rhs := bool_not.comp (XORSAT.computableInPolyTime_sum.comp bits)
  exact encAffineEquation_mk_polyTime N (map (fst N B)) rhs

theorem row_tags_poly : ComputableInPolyTime rowTags R Ts := by
  let sub := cons' id' short_subrows_poly
  let entries := mapWithInput (f := fun (r : Clause Nat) t => (r,separation t)) sub
    ((fst R R).prod (separation_poly.comp (snd R R)))
  exact ternary_poly.ite entries (const [])

theorem tags_poly : ComputableInPolyTime tags M Ts :=
  flatMapWithInput (snd G C) (row_tags_poly.comp (snd M R))

private theorem selected_poly : ComputableInPolyTime selected (encPair Ts Bs) C :=
  (map ((fst T B).fst')).comp ((filter (snd T B)).comp (zip T B))

private theorem ambient_poly : ComputableInPolyTime ContextGround.ambient M G :=
  (listAppend' (fst G C) (ContextComponent.frame_facts_poly.comp (snd G C))).of_enc_eq
    (fun _ => by rw [ContextGround.ambient]; rfl)

theorem affine_plan_poly : ComputableInPolyTime affinePlan M C := by
  let qs := snd M Ts
  let request := (ambient_poly.comp (fst M Ts)).prod ((map (snd R E)).comp qs)
  let answers := (AffineSharedElimination.run_poly.comp request).snd'
  exact (selected_poly.comp ((qs.prod answers).comp (id'.prod tags_poly))).of_enc_eq (fun _ => rfl)

theorem binary_query_poly : ComputableInPolyTime Relaxation.binaryQuery M C :=
  listAppend' Relaxation.binary_frame_poly (Cofactor.AffineHorn.asCNF_poly.comp Relaxation.narrow_board_poly)

theorem binary_rejects_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × Clause Nat => binaryRejects p.1 p.2) (encPair Oracle R) B := by
  let x := fst (encPair Oracle R) R
  let y := snd (encPair Oracle R) R
  exact anyWithInput (short_subrows_poly.comp (snd Oracle R))
    (BinaryFrameMonomials.SharedProjection.clauseCheck_poly.comp (x.fst'.prod y))

theorem remove_poly : ComputableInPolyTime
    (fun p : (CNF Nat × GuardImplicationTable.Oracle) × Clause Nat => remove p.1 p.2)
    (encPair P R) B := by
  let data := fst P R
  let row := snd P R
  have affine := contains data.fst' row
  have binary := binary_rejects_poly.comp (data.snd'.prod row)
  exact bool_and' (ternary_poly.comp row) (bool_or' affine binary)

theorem prune_poly : ComputableInPolyTime prune M M := by
  let data := affine_plan_poly.prod (GuardImplicationTable.build_poly.comp binary_query_poly)
  let input := encPair M P
  let keep := bool_not.comp (remove_poly.comp (((fst input R).snd').prod (snd input R)))
  have frame := filterWithInput (test := fun (p : Mixed × (CNF Nat × GuardImplicationTable.Oracle)) r =>
    !remove p.2 r) ((fst M P).snd') keep
  exact ((fst G C).prod (frame.comp (id'.prod data))).of_enc_eq (fun _ => rfl)

theorem decide_reduced_poly (rank cap held width : Nat) :
    ComputableInPolyTime (decideReduced rank cap held width) M O := by
  let affine := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let empty := (listIsEmpty' R).comp (snd G C)
  exact empty.ite ((optionSome B).comp affine) (Relaxation.attempt_poly rank cap held width)

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O :=
  (decide_reduced_poly rank cap held width).comp prune_poly

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rank cap held width).comp Raw.decode_poly)
    (Relaxation.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune
