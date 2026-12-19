import ResidualNAEQuadraticCliqueRecoveredThreshold
import ResidualNAEQuadraticCliqueNarrowNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NarrowBand (Cell)

set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev V := encPair N N
private abbrev Vs := encList V
private abbrev A := encPair N (encPair N N)
private abbrev E := encEnergy
private abbrev D := encPair Ws Ns
private abbrev Base := encPair N Ns
private abbrev Q := encPair Base I
private abbrev O := encOption B

theorem weight_at_poly : ComputableInPolyTime (fun p : List Coupling × Key => weightAt p.1 p.2)
    (encPair Ws encKey) N := by
  let Z := encPair Ws encKey
  let key := beq (snd Z W).fst' (fst Z W).snd'
  let chosen := findWithInput (test := fun (p : List Coupling × Key) row => row.1 == p.2)
    (fst Ws encKey) key
  let read := intBin_natAbs.comp (snd Z W).snd'
  have answer := optionElimWithInput (body := fun (_ : List Coupling × Key) (r : Coupling) => r.2.natAbs)
    chosen (const 0) read
  exact answer.of_enc_eq (fun ⟨es,k⟩ => by
    cases h : es.find? (fun r => r.1 == k) <;> simp [weightAt,h])

theorem anchor_names_poly : ComputableInPolyTime anchorNames Ns A := by
  let head := listHeadDWithInput (id' (encIn := Ns)) (const 0)
  let next := fun k => head.comp (listDropWithInput (id' (encIn := Ns)) (const k (encOut := U)))
  exact head.prod ((next 1).prod (next 2))

private theorem anchor_weight_poly : ComputableInPolyTime (fun p : List Coupling × (Nat × Nat × Nat) =>
    anchorWeight p.1 p.2) (encPair Ws A) N := by
  let es := fst Ws A
  let a := snd Ws A
  let read {u v : List Coupling × (Nat × Nat × Nat) → Nat}
      (left : ComputableInPolyTime u (encPair Ws A) N) (right : ComputableInPolyTime v (encPair Ws A) N) :=
    weight_at_poly.comp (es.prod (edge_poly.comp (left.prod right)))
  let uv := read a.fst' a.snd'.fst'
  let uz := read a.fst' a.snd'.snd'
  let vz := read a.snd'.fst' a.snd'.snd'
  exact binary_sqrt' (binary_div' (binary_mul' uv uz) (binary_mul' (const 2) vz))

private theorem guess_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => guess p.1 p.2) D Vs := by
  let names := snd Ws Ns
  let es := fst Ws Ns
  let a := anchor_names_poly.comp names
  let root := anchor_weight_poly.comp (es.prod a)
  let P := encPair Ws V
  let H := encPair P Ns
  let work := fst H N
  let p := work.fst'
  let x := snd H N
  let u := p.snd'.fst'
  let anchor := p.snd'.snd'
  let coefficient := weight_at_poly.comp (p.fst'.prod (edge_poly.comp (u.prod x)))
  let own := (beq x u).ite anchor (binary_div' coefficient (binary_mul' (const 2) anchor))
  let candidate := mapWithInput (f := fun (q : (List Coupling × (Nat × Nat)) × List Nat) x =>
    (x,fromAnchor q.1.1 q.1.2.1 q.1.2.2 x)) (snd P Ns) (x.prod own)
  exact candidate.comp ((es.prod (a.fst'.prod root)).prod names)

theorem validate_poly : ComputableInPolyTime (fun p : List Coupling × List VertexWeight =>
    validate p.1 p.2) (encPair Ws Vs) B := by
  let rows := snd Ws Vs
  let materialize := (fst Ws Vs).prod (rows.prod (weighted_rows_poly.comp rows))
  let P := encPair Vs Ws
  let S := encPair Ws P
  let es := fst Ws P
  let ws := (snd Ws P).fst'
  let template := (snd Ws P).snd'
  let enough := binary_le' (const 3) ((length_list_binary V).comp ws)
  let positive := allWithInput (test := fun (_ : List Coupling × (List VertexWeight × List Coupling)) v =>
    decide (0 < v.2)) ws (binary_lt' (const 0) (snd S V).snd')
  let cards := beq ((length_list_binary W).comp es) ((length_list_binary W).comp template)
  let cover := allWithInput (test := fun (p : List Coupling × (List VertexWeight × List Coupling)) row =>
    p.2.2.contains row) es (contains (template.comp (fst S W)) (snd S W))
  exact (bool_and' (bool_and' (bool_and' enough positive) cards) cover).comp materialize

theorem recover_on_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => recoverOn p.1 p.2)
    D (encOption Vs) := by
  let proposal := (fst Ws Ns).prod guess_poly
  exact (validate_poly.ite ((optionSome Vs).comp (snd Ws Vs)) (const none)).comp proposal

theorem normalize_poly : ComputableInPolyTime Budget.normalize E E :=
  Budget.transport_poly.comp ((const []).prod id')

private theorem recover_canonical_poly : ComputableInPolyTime (fun es : List Coupling => recoverOn es (liveNames es))
    Ws (encOption Vs) := recover_on_poly.comp (id'.prod live_poly)

theorem recover_poly : ComputableInPolyTime recover E (encOption Vs) :=
  recover_canonical_poly.comp ((snd I Ws).comp normalize_poly)

private theorem within_poly : ComputableInPolyTime (fun p : Query × Cell => within p.1 p.2) (encPair Q V) B := by
  let q := fst Q V
  let p := snd Q V
  let base := q.fst'.fst'
  let ds := q.fst'.snd'
  let sum := binary_sum.comp ds
  let n := (length_list_binary N).comp ds
  let chosen := binary_add' (binary_mul' base p.fst') p.snd'
  let total := binary_add' (binary_mul' base n) sum
  let cast := intBin_natCast
  let diff := intBin_sub' (intBin_mul' (const 2) (cast.comp chosen)) (cast.comp total)
  have test := intBin_le' (intBin_mul' diff diff) q.snd'
  exact test.of_enc_eq (fun _ => by simp [within,imbalance,selectedWeight,pow_two])

private theorem run_grid_poly : ComputableInPolyTime (fun p : Query × Nat => runGrid p.1 p.2) (encPair Q U) B := by
  let q := fst Q U
  let ds := q.fst'.snd'
  let grid := NarrowBand.grid_poly.comp (((length_list N).comp ds).prod (snd Q U))
  let table := NarrowBand.table_poly.comp (grid.prod ds)
  exact anyWithInput (test := fun (p : Query × Nat) r => within p.1 r) table
    (within_poly.comp ((fst (encPair Q U) V).fst'.prod (snd (encPair Q U) V)))

theorem decide_band_poly (degree : Nat) : ComputableInPolyTime (decideBand degree) Q O := by
  let ds := (fst Base I).snd'
  let limit := (NarrowBand.mass_limit_poly degree).comp ds
  let small := binary_le' (binary_sum.comp ds) (unary_to_binary.comp limit)
  let mass := (NarrowBand.bounded_mass_poly degree).comp ds
  let answer := (optionSome B).comp (run_grid_poly.comp (id'.prod mass))
  exact (intBin_lt' (snd Base I) (const 0)).ite_decide (const (some false)) (small.ite answer (const none))

private theorem weights_query_poly : ComputableInPolyTime (fun p : Int × List VertexWeight => weightsQuery p.1 p.2)
    (encPair I Vs) Q := by
  let ws := snd I Vs
  let weights := (map (snd N N)).comp ws
  let prepared := NarrowBand.prepare_poly.comp weights
  let shift := intBin_natCast.comp (diagonal_poly.comp ws)
  exact prepared.prod (intBin_add' (fst I Vs) shift)

theorem fast_poly (degree : Nat) : ComputableInPolyTime (fast degree) E O := by
  let factors := recover_canonical_poly.comp (snd I Ws)
  let query := weights_query_poly.comp ((fst E Vs).fst'.prod (snd E Vs))
  have direct := optionElimWithInput (body := fun (e : Energy) ws => decideBand degree (weightsQuery e.1 ws))
    factors (const none) ((decide_band_poly degree).comp query)
  have ready : ComputableInPolyTime (fun e : Energy => (recoverOn e.2 (liveNames e.2)).bind
      (fun ws => decideBand degree (weightsQuery e.1 ws))) E O :=
    direct.of_enc_eq (fun e => by cases h : recoverOn e.2 (liveNames e.2) <;> simp [h])
  exact ready.comp normalize_poly

theorem run_poly (degree : Nat) : ComputableInPolyTime (run degree) E O := by
  have direct := optionElimWithInput (body := fun (_ : Energy) b => some b)
    (fast_poly degree) CliqueBalance.run_poly ((optionSome B).comp (snd E B))
  exact direct.of_enc_eq (fun e => by cases h : fast degree e <;> simp [run,h])

theorem solve_poly (degree : Nat) : ComputableInPolyTime (solve degree) encCNF O := by
  have direct := optionElimWithInput (body := fun (_ : CNF Nat) e => run degree e)
    compile_poly (const none) ((run_poly degree).comp (snd encCNF E))
  exact direct.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms recover_on_poly
#print axioms recover_poly
#print axioms decide_band_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover
