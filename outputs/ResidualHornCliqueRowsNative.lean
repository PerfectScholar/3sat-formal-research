import ResidualHornCliqueRows
import CslibFrontier.Computability.Complexity.Parameterized

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.CliqueRows

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encEqn encSystem)

set_option maxHeartbeats 1750000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

abbrev encoding : Mixed ↪ List Bool := encPair encSystem encCNF

private abbrev J := encCliqueInstance
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev V := encPair N N
private abbrev Vs := encList V
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev I := encPair J V
private abbrev T := encPair I V

theorem width_poly : ComputableInPolyTime width J U := by
  let graph := encCliqueInstance_graph_polyTime (id' (encIn := J))
  let verts := encGraph_vertices_polyTime graph
  let ceiling := unary_add' ((length_list N).comp verts) (const (encOut := U) 1)
  let target := encCliqueInstance_m_polyTime (id' (encIn := J))
  exact (binary_min_unary' ceiling target).of_enc_eq (fun q => by simp [width,min_comm])

theorem slots_poly : ComputableInPolyTime slots J K :=
  ((map unary_to_binary).comp (unary_range' width_poly)).of_enc_eq
    (fun q => by simp [slots])

theorem vertices_poly : ComputableInPolyTime vertices J K :=
  (AutarkyProfile.dedup_poly N).comp (encGraph_vertices_polyTime
    (encCliqueInstance_graph_polyTime (id' (encIn := J))))

theorem copies_poly : ComputableInPolyTime copies J Vs := by
  let E := encPair J N
  let atSlot := mapWithInput (f := fun (p : CliqueInstance × Nat) v => (p.2,v))
    (vertices_poly.comp (fst J N)) ((fst E N).snd'.prod (snd E N))
  exact flatMapWithInput (f := fun (q : CliqueInstance) i => (vertices q).map fun v => (i,v))
    slots_poly atSlot

theorem label_poly : ComputableInPolyTime (fun p : CliqueInstance × Copy => label p.1 p.2) I N := by
  let c := snd J V
  let span := unary_to_binary.comp (width_poly.comp (fst J V))
  exact binary_add' (binary_mul.comp (c.snd'.prod span)) c.fst'

theorem board_poly : ComputableInPolyTime board J encSystem := by
  let D := encPair J N
  let env := fst D N
  let data := env.fst'.prod (env.snd'.prod (snd D N))
  let lane := mapWithInput (f := fun (p : CliqueInstance × Nat) v => label p.1 (p.2,v))
    (vertices_poly.comp (fst J N)) (label_poly.comp data)
  let row := encAffineEquation_mk_polyTime N lane (const (encOut := B) true)
  exact mapWithInput (f := fun (q : CliqueInstance) i => band q i) slots_poly row

private theorem bad_poly : ComputableInPolyTime (fun p : (CliqueInstance × Copy) × Copy =>
    bad p.1.1 p.1.2 p.2) T B := by
  let q := (fst I V).fst'
  let l := (fst I V).snd'
  let r := snd I V
  let g := encCliqueInstance_graph_polyTime q
  let adj := Graph.computableInPolyTime_adjBool_comp g l.snd' r.snd'
  exact (beq l.fst' r.fst').ite (bool_not.comp (beq l.snd' r.snd')) (bool_not.comp adj)

private theorem denial_poly : ComputableInPolyTime
    (fun p : (CliqueInstance × Copy) × Copy => denial p.1.1 p.1.2 p.2) T R := by
  let p := fst I V
  let r := p.fst'.prod (snd I V)
  let a := (label_poly.comp p).prod (const (encOut := B) false)
  let b := (label_poly.comp r).prod (const (encOut := B) false)
  exact cons' a (cons' b (const ([] : Clause Nat)))

theorem conflicts_poly : ComputableInPolyTime conflicts J C := by
  let available := copies_poly.comp (fst J V)
  let pick := filterWithInput (test := fun (p : CliqueInstance × Copy) r => bad p.1 p.2 r) available bad_poly
  let rows := mapWithInput (f := fun (p : CliqueInstance × Copy) r => denial p.1 p.2 r) pick denial_poly
  exact flatMapWithInput (f := fun (q : CliqueInstance) p =>
    ((copies q).filter (bad q p)).map (denial q p)) copies_poly rows

theorem encode_poly : ComputableInPolyTime encode J encoding := board_poly.prod conflicts_poly

def projectedRows (p : Mixed) : Nat := (PositiveDefects.OrientedHorn.prepare p).1.length

theorem projectedRows_le (p : Mixed) : projectedRows p ≤ p.1.length :=
  (AffineRelativeBasis.select_length ..).trans (AffineRows.project_length ..)

theorem prepared_parameter (q : CliqueInstance) : projectedRows (encode q) ≤ q.m :=
  (projectedRows_le _).trans ((row_parameter q).le.trans (min_le_left _ _))

theorem reduction :
    FPTReducible encCliqueInstance encoding CliqueInstance.m projectedRows Clique Language :=
  FPTReducible.of_computableInPolyTime (h := id) encode_poly prepared_parameter encode_exact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.CliqueRows
