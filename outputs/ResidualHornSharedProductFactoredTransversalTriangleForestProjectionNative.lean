import ResidualHornSharedProductFactoredTransversalTriangleForestNative
import ResidualHornSharedProductFactoredTransversalTriangleForestProjection
import ResidualHornSharedProductFactoredTransversalTriangleNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedJoinHardness (encFrames)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read)

set_option maxRecDepth 19500
set_option maxHeartbeats 4900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev PN := encOption N
private abbrev Ns := encList N
private abbrev S := encPlan
private abbrev E := encPlanRow
private abbrev T := encTable
private abbrev Ed := encPair N N
private abbrev Gr := encGraph
private abbrev GS := encPair Gr S
private abbrev Q := encPair (encPair C Gr) S
private abbrev O := encOption B
private abbrev M := encMask
private abbrev MaskJob := encPair (encPair GS N) R
private abbrev Input := encPair Q R

theorem groups_poly : ComputableInPolyTime groups S Ns := map (fst N PN)

theorem forest_outside_poly :
    ComputableInPolyTime (fun q : Plan × Nat => outside q.1 q.2) (encPair S N) B :=
  bool_not.comp (contains (groups_poly.comp (fst S N)) (binary_div' (snd S N) (const 3)))

private theorem order_push_poly :
    ComputableInPolyTime (fun q : (Bool × List Nat) × PlanRow => orderPush q.1 q.2)
      (encPair (encPair B Ns) E) (encPair B Ns) := by
  let Ch := encPair B Ns
  let A := encPair Ch E
  let old := fst Ch E
  let next := snd Ch E
  let parent := optionElimWithInput (body := fun (q : (Bool × List Nat) × PlanRow) v => q.1.2.contains v)
    next.snd' (const true) (contains (old.snd'.comp (fst A N)) (snd A N))
  let unique := bool_not.comp (contains old.snd' next.fst')
  exact (bool_and' (bool_and' old.fst' unique) parent).prod (cons' next.fst' old.snd')

theorem order_check_poly : ComputableInPolyTime orderCheck S B := by
  let Ch := encPair B Ns
  let step := order_push_poly.comp ((snd S Ch).comp (fst (encPair S Ch) E) |>.prod (snd (encPair S Ch) E))
  have tape : ComputableInPolyTime List.reverse S S := listReverse E
  have bytes (p : Plan) (t : Bool × List Nat) (e : PlanRow) (used : e ∈ p.reverse) :
      (Ch (orderPush t e)).length ≤ (Ch t).length + (2*(S p).length+1) := by
    have entry := length_le_encList_of_mem E (List.mem_reverse.mp used)
    have key : (N e.1).length ≤ (S p).length := (length_le_encPair_left N PN e).trans entry
    have bitLength (b : Bool) : (B b).length = 1 := by cases b <;> rfl
    change (encPair B Ns (orderPush t e)).length ≤ (encPair B Ns t).length + _
    simp only [orderPush,length_encPair,bitLength,Ns,encList_cons,List.length_append,length_frame]
    omega
  let fold := foldlWithInput_of_bounded_growth (encA := E) (encL := S) (encB := Ch)
    (list := List.reverse) (step := fun (_ : Plan) => orderPush)
    (growth := fun p => 2*(S p).length+1) (const (true,[]))
    ⟨tape,step,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),bytes⟩
  exact (fst B Ns).comp fold

private theorem linked_poly :
    ComputableInPolyTime (fun p : Plan × (Nat × Nat) => linked p.1 p.2.1 p.2.2) (encPair S Ed) B := by
  let plan := fst S Ed
  let v := (snd S Ed).fst'
  let u := (snd S Ed).snd'
  let group := groups_poly.comp plan
  let left := bool_not.comp (contains group v)
  let right := bool_not.comp (contains group u)
  let same := beq v u
  let edge := contains plan (v.prod ((optionSome N).comp u))
  let back := contains plan (u.prod ((optionSome N).comp v))
  exact bool_or' (bool_or' (bool_or' (bool_or' left right) same) edge) back

theorem check_poly : ComputableInPolyTime check Q B := by
  let s := snd (encPair C Gr) S
  let f := (fst (encPair C Gr) S).fst'
  let n := unary_succ.comp ((length_list R).comp f)
  let Z := encPair Q N
  let limit := unary_to_binary.comp (n.comp (fst Q N))
  let less := binary_lt' (snd Q N) limit
  let live := allWithInput (test := fun (p : Request) i => decide (i < p.1.1.length+1))
    (groups_poly.comp s) less
  let gr := (fst (encPair C Gr) S).snd'
  let e := snd Q Ed
  let block := (binary_div' e.fst' (const 3)).prod (binary_div' e.snd' (const 3))
  let test := linked_poly.comp ((s.comp (fst Q Ed)).prod block)
  let allEdges := allWithInput (test := fun (p : Request) (e : Nat × Nat) => linked p.2 (e.1/3) (e.2/3)) gr test
  exact bool_and' (bool_and' (order_check_poly.comp s) live) allEdges

private theorem block_list_poly (j : Nat) :
    ComputableInPolyTime (fun p : (Fans.Graph × Plan) × Nat => blockList p.1.1 p.1.2 p.2 j)
      (encPair GS N) Ns := by
  let Q := encPair GS N
  let g := (fst GS N).fst'
  let i := snd GS N
  let near := (neighbours_poly j).comp (g.prod i)
  let plan := (fst Q N).fst'.snd'
  exact filterWithInput
    (test := fun (p : (Fans.Graph × Plan) × Nat) (v : Nat) => outside p.1.2 v)
    near (forest_outside_poly.comp (plan.prod (snd Q N)))

private theorem start_mask_poly :
    ComputableInPolyTime (fun p : ((Fans.Graph × Plan) × Nat) × Pins =>
      startMask p.1.1.1 p.1.1.2 p.1.2 p.2) MaskJob M := by
  let ctx := fst (encPair GS N) R
  let pins := snd (encPair GS N) R
  let bit (j : Nat) := clear_bit_poly.comp (((block_list_poly j).comp ctx).prod pins)
  exact (bit 0).prod ((bit 1).prod (bit 2))

theorem start_poly :
    ComputableInPolyTime (fun p : (Fans.Graph × Plan) × Pins => start p.1.1 p.1.2 p.2)
      (encPair GS R) T := by
  let Q := encPair GS R
  let item := snd Q E
  let p := fst Q E
  let view := (p.fst'.prod item.fst').prod p.snd'
  exact mapWithInput (f := fun (p : (Fans.Graph × Plan) × Pins) e =>
    (e.1,startMask p.1.1 p.1.2 e.1 p.2)) (fst GS R).snd'
      (item.fst'.prod (start_mask_poly.comp view))

theorem attempt_poly :
    ComputableInPolyTime (fun p : Request × Pins => attempt p.1 p.2) Input O := by
  let request := fst Q R
  let g := request.fst'.snd'
  let s := request.snd'
  let ready := start_poly.comp ((g.prod s).prod (snd Q R))
  let decision := forest_run_poly.comp (g.prod (s.prod ready))
  exact (check_poly.comp request).ite ((optionSome B).comp decision) (const none)

theorem remaining_edges_poly :
    ComputableInPolyTime (fun q : Fans.Graph × Plan => remainingEdges q.1 q.2) GS C := by
  let s := (fst GS Ed).snd'
  let e := snd GS Ed
  let keep := bool_and' (forest_outside_poly.comp (s.prod e.fst')) (forest_outside_poly.comp (s.prod e.snd'))
  exact edge_rows_poly.comp (filterWithInput
    (test := fun (p : Fans.Graph × Plan) (e : Nat × Nat) => outside p.2 e.1 && outside p.2 e.2)
    (fst Gr S) keep)

theorem remaining_board_poly : ComputableInPolyTime
    (fun q : CNF Nat × Plan => remainingBoard q.1 q.2) (encPair C S) AffineRows.encSystem := by
  let Q := encPair C S
  let f := fst C S
  let positions := unary_range' (unary_succ.comp ((length_list R).comp f))
  let gr := groups_poly.comp (fst Q U).snd'
  let test := bool_not.comp (contains gr (unary_to_binary.comp (snd Q U)))
  let surviving := filterWithInput (test := fun (p : CNF Nat × Plan) i => !(groups p.2).contains i)
    positions test
  let pos (j : Nat) := (slot_binary_poly j).comp unary_to_binary
  let labels := cons' (pos 0) (cons' (pos 1) (cons' (pos 2) (const [])))
  exact (map (encAffineEquation_mk_polyTime N labels (const true))).comp surviving

theorem source_graph_poly : ComputableInPolyTime graph C Gr := by
  let L := BatchBinary.encLit
  let project (i : Nat) := (fst N B).comp
    (listGetDWithInput (encA := L) (id' (encIn := R)) (const (encOut := U) i) (0,false))
  let compile := (map ((project 0).prod (project 1))).comp Triangle.encode_poly.fst'
  exact compile.of_enc_eq (fun f => by
    simp [Function.comp_def,Triangle.encode,edgeRows,List.map_map,edge])

def attemptSource (f : CNF Nat) (s : Plan) (ps : Pins) : Option Bool :=
  attempt ((f,graph f),s) ps

theorem attempt_source_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Plan) × Pins => attemptSource p.1.1 p.1.2 p.2)
      (encPair (encPair C S) R) O := by
  let p := fst (encPair C S) R
  let f := p.fst'
  let program := (f.prod (source_graph_poly.comp f)).prod p.snd'
  exact attempt_poly.comp (program.prod (snd (encPair C S) R))

theorem attempt_source_exact {f : CNF Nat} {s : Plan} {ps : Pins} {b : Bool}
    (hit : attemptSource f s ps = some b)
    (edges : (remainingEdges (graph f) s).eval (read ps) = true)
    (parity : (remainingBoard f s).Holds (read ps)) :
    b = true ↔ ∃ a,Agrees s a (read ps) ∧ (encode f).1.eval a = true ∧ (board f).Holds a :=
  attempt_exact (p := ((f,graph f),s)) (graph_shaped f) hit edges parity

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest
