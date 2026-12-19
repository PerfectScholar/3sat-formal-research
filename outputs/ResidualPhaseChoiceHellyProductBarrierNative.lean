import ResidualPhaseChoiceHellyProductBarrier
import ResidualPhaseChoiceHellyProductNative
import PvsNPNativeBridge

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice Domain State Relation options)
open BinaryAffine (Lit)
open Anchored (Data)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_poly)

private abbrev B := encBool
private abbrev U := encUnary
private abbrev N := encNat
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair R U
private abbrev G := encList D
private abbrev V := encPair U L
private abbrev Vs := encList V
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev Y := encPair V E
private abbrev Z := encPair L (encPair L L)

abbrev encData := encPair (encPair T D) (encPair T Vs)

set_option maxHeartbeats 5200000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private theorem sites_poly : ComputableInPolyTime sites C (encList (encPair N U)) :=
  (zipIdx N).comp ((AutarkyProfile.dedup_poly N).comp SAT.computableInPolyTime_vars)

private theorem variable_row_poly : ComputableInPolyTime variableRow (encPair N U) D := by
  let v := fst N U
  let low := v.prod (const (encOut := B) false)
  let high := v.prod (const (encOut := B) true)
  exact (cons' low (cons' high (const (encOut := R) []))).prod (unary_add' (snd N U) (const 4))

private theorem exterior_poly : ComputableInPolyTime exterior C G := (map variable_row_poly).comp sites_poly

private theorem clause_vals_poly : ComputableInPolyTime clauseVals C R := by
  have mark := unary_to_binary.prod (const (encIn := U) (encOut := B) true)
  exact (map mark).comp (ComputableInPolyTime.range.comp (length_list R))

private theorem pivot_poly : ComputableInPolyTime pivot C D :=
  (listAppend' (const (encOut := R) privateVals) clause_vals_poly).prod (const (encOut := U) 0)

private theorem rows_poly : ComputableInPolyTime rows C G :=
  cons' pivot_poly (listAppend' (const (encOut := G) anchorRows) exterior_poly)

private theorem fits_poly : ComputableInPolyTime (fun p : CNF Nat × Lit × Choice => fits p.1 p.2.1 p.2.2)
    (encPair C (encPair L V)) B := by
  change ComputableInPolyTime _ (encPair (encList R) (encPair L V)) B
  let args := snd (encList R) (encPair L V)
  let w := args.fst'
  let a := args.snd'
  let row := listGetD_binary (encA := R) [] (fst (encList R) (encPair L V)) w.fst'
  have anchor := bool_or' w.snd' (bne (binary_add' w.fst' (const 1)) (unary_to_binary.comp a.fst'))
  have outer := bool_or' (bool_not.comp w.snd') (bool_not.comp (contains row a.snd'))
  exact ((unary_lt' a.fst' (const 4)).ite anchor outer).of_enc_eq (fun p => by
    by_cases small : p.2.2.1 < 4 <;> simp [fits,small])

private theorem admits_edge_poly : ComputableInPolyTime (fun p : CNF Nat × (Choice × Choice) => admitsEdge p.1 p.2)
    (encPair C E) B := by
  let f := fst C E
  let left := (snd C E).fst'
  let right := (snd C E).snd'
  have a := fits_poly.comp (f.prod (left.snd'.prod right))
  have b := fits_poly.comp (f.prod (right.snd'.prod left))
  exact (beq left.fst' (const 0)).ite a ((beq right.fst' (const 0)).ite b (bne left.fst' right.fst'))

private theorem links_poly : ComputableInPolyTime (fun p : CNF Nat × List Choice => links p.1 p.2)
    (encPair C Vs) T := by
  let J := encPair C Vs
  let args := fst (encPair J V) V
  let b := snd (encPair J V) V
  have gate := admits_edge_poly.comp (args.fst'.fst'.prod (args.snd'.prod b))
  have keep := filterWithInput (test := fun (p : (CNF Nat × List Choice) × Choice) b => admitsEdge p.1.1 (p.2,b))
    (fst J V).snd' gate
  have neighbors := mapWithInput (f := fun (p : (CNF Nat × List Choice) × Choice) b => (p.2,b)) keep
    ((fst (encPair J V) V).snd'.prod (snd (encPair J V) V))
  exact flatMapWithInput (f := fun (p : CNF Nat × List Choice) a =>
    (p.2.filter fun b => admitsEdge p.1 (a,b)).map (a,·)) (snd C Vs) neighbors

theorem state_poly : ComputableInPolyTime state C S :=
  rows_poly.prod (links_poly.comp (id'.prod (ChoicePair.options_poly.comp rows_poly)))

theorem data_poly : ComputableInPolyTime data C encData := by
  let after := ChoiceHelly.project_poly.comp (state_poly.prod pivot_poly)
  exact ((state_poly.snd').prod pivot_poly).prod ((after.snd').prod (ChoicePair.options_poly.comp after.fst'))

theorem query_poly : ComputableInPolyTime localQuery C encData :=
  ShortTail.narrow_poly.comp ((Critical.trim_poly.comp data_poly).prod (const (encOut := encPair Y Z) (anchors,privateTriple)))

theorem reduce_poly : ComputableInPolyTime reduce C encData := query_poly.comp legalize_poly

def Uncovered : Set Data := {d | ¬ AllCoherent d}

theorem uncovered_reduction : PolyTimeReducible C encData ThreeSAT Uncovered :=
  ⟨reduce,reduce_poly,fun f => (reduction_exact f).symm⟩

theorem uncovered_npHard : NPHard encData Uncovered := ThreeSAT_npComplete.2.trans uncovered_reduction

theorem P_eq_NP_of_product_cover (decideCover : Data → Bool)
    (time : ComputableInPolyTime decideCover encData B)
    (exactOnProducts : ∀ d, shape d (tagged d) = true → (decideCover d = true ↔ AllCoherent d))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !decideCover (reduce f)) (bool_not.comp (time.comp reduce_poly)) _ enc
  intro f
  have good : shape (reduce f) (tagged (reduce f)) = true := query_shape _
  rw [← reduction_exact f,← exactOnProducts (reduce f) good]
  cases decideCover (reduce f) <;> simp

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier
