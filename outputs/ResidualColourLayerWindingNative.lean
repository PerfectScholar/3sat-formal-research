import ResidualColourLayerWinding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.ColourApexFold.LayerWinding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev Us := encList U
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair Ns Es
private abbrev D := encPair U U
private abbrev I := encList D
private abbrev C := encCNF
private abbrev M := encPair XORSAT.encoding C
private abbrev O := encOption encBool

set_option maxHeartbeats 1000000

private theorem range_poly : ComputableInPolyTime List.range U Us :=
  (unary_range' (id' (encIn := U))).of_enc_eq (fun _ => by simp)

private theorem next_poly : ComputableInPolyTime (fun p : Nat × Nat => nextColumn p.1 p.2) D U := by
  let w := fst U U
  let next := unary_add' (snd U U) (const (encOut := U) 1)
  exact ((unary_lt' next w).ite next (const 0)).of_enc_eq
    (fun p => by simp only [nextColumn,decide_eq_true_eq])

private theorem position_poly : ComputableInPolyTime (fun p : Nat × Nat × Nat => position p.1 p.2.1 p.2.2)
    (encPair U D) U := by
  let ks := snd U D
  exact unary_add' (unary_mul' (fst U D) ks.fst') ks.snd'

private theorem arcs_poly : ComputableInPolyTime (fun p : Nat × Nat × Nat => arcs p.1 p.2.1 p.2.2)
    (encPair U D) I := by
  let p := fst (encPair U D) U
  let i := snd (encPair U D) U
  let n := p.fst'
  let levels := p.snd'
  let start := position_poly.comp (n.prod (levels.fst'.prod i))
  let finish := position_poly.comp (n.prod (levels.snd'.prod (next_poly.comp (n.prod i))))
  exact mapWithInput (f := fun (q : Nat × Nat × Nat) i =>
    (position q.1 q.2.1 i,position q.1 q.2.2 (nextColumn q.1 i)))
    (range_poly.comp (fst U D)) (start.prod finish)

private theorem cross_arcs_poly : ComputableInPolyTime (fun p : Nat × Nat => crossArcs p.1 p.2) D I := by
  let n := fst U U
  let k := snd U U
  let next := unary_add' k (const (encOut := U) 1)
  exact listAppend' (arcs_poly.comp (n.prod (k.prod next))) (arcs_poly.comp (n.prod (next.prod k)))

private theorem apex_index_poly :
    ComputableInPolyTime (fun p : Nat × Nat => position p.1 (p.2+1) 0) D U :=
  position_poly.comp ((fst U U).prod ((unary_add' (snd U U) (const (encOut := U) 1)).prod (const 0)))

private theorem spokes_poly : ComputableInPolyTime (fun p : Nat × Nat => spokes p.1 p.2) D I := by
  let p := fst D U
  let i := snd D U
  exact mapWithInput (f := fun (q : Nat × Nat) i => (position q.1 q.2 i,position q.1 (q.2+1) 0))
    (range_poly.comp (fst U U)) ((position_poly.comp (p.fst'.prod (p.snd'.prod i))).prod
      (apex_index_poly.comp p))

theorem required_poly : ComputableInPolyTime (fun p : Nat × Nat => required p.1 p.2) D I := by
  let n := fst U U
  let h := snd U U
  let bottom := arcs_poly.comp (n.prod ((const (encOut := U) 0).prod (const (encOut := U) 0)))
  let p := fst D U
  let k := snd D U
  let bands := flatMapWithInput (f := fun (q : Nat × Nat) k => crossArcs q.1 k)
    (range_poly.comp h) (cross_arcs_poly.comp (p.fst'.prod k))
  exact listAppend' bottom (listAppend' bands spokes_poly)

private theorem vertex_poly : ComputableInPolyTime (fun p : Graph × Nat => vertexAt p.1 p.2)
    (encPair H U) N := by
  simpa only [vertexAt,List.getD_eq_getElem?_getD] using
    listGetDWithInput (fst H U).fst' (snd H U) (0 : Nat)

private theorem has_link_poly : ComputableInPolyTime (fun p : Graph × Edge => hasLink p.1 p.2)
    (encPair H D) encBool := by
  let g := fst H D
  let e := snd H D
  let a := vertex_poly.comp (g.prod e.fst')
  let b := vertex_poly.comp (g.prod e.snd')
  exact adjacent_poly.comp (g.prod (a.prod b))

private theorem g_size_poly : ComputableInPolyTime (fun g : Graph => g.1.length) H U :=
  (length_list N).comp (fst Ns Es)

private theorem shape_poly : ComputableInPolyTime (fun p : Graph × Nat × Nat => shape p.1 p.2.1 p.2.2)
    (encPair H D) encBool := by
  let g := fst H D
  let dims := snd H D
  let width := unary_to_binary.comp dims.fst'
  let m := binary_mod' width (const (encOut := N) 2)
  let odd := beq m (const (encOut := N) 1)
  let room := unary_lt' (apex_index_poly.comp dims) (g_size_poly.comp g)
  let q := fst (encPair H D) D
  let e := snd (encPair H D) D
  let check := allWithInput (test := fun (p : Graph × Nat × Nat) e => hasLink p.1 e)
    (required_poly.comp dims) (has_link_poly.comp (q.fst'.prod e))
  exact bool_and' (bool_and' odd room) check

private theorem at_width_poly : ComputableInPolyTime (fun p : Graph × Nat => atWidth p.1 p.2)
    (encPair H U) encBool := by
  let p := fst (encPair H U) U
  let h := snd (encPair H U) U
  exact anyWithInput (test := fun (q : Graph × Nat) h => shape q.1 q.2 h)
    (range_poly.comp (g_size_poly.comp (fst H U))) (shape_poly.comp (p.fst'.prod (p.snd'.prod h)))

theorem rejects_poly : ComputableInPolyTime rejects H encBool :=
  anyWithInput (test := fun (g : Graph) n => atWidth g n) (range_poly.comp g_size_poly) at_width_poly

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  have test := rejects_poly.comp (snd M H)
  have result := test.ite (const (encOut := O) (some false)) (const none)
  have res := optionMapWithInput (f := fun (_ : Mixed) g => if rejects g then some false else none) read_graph_poly result
  exact (optionGetDWithInput res (const (encOut := O) none)).of_enc_eq
    (fun s => by cases h : readGraph s <;> simp [attempt,h])

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp Raw.decode_poly)
    (PairQuotient.solve_cnf_poly rank cap held width)

end CanonicalResidual.ColourApexFold.LayerWinding
