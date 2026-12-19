import ResidualColourNeighbourhoodBoundaryNAEWeightedTriangleLower

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleLower

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar (Coupling encCoupling encKey)
open CanonicalResidual.NAE.QuadraticStar.Batch

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev C := encCoupling
private abbrev Cs := encList C
private abbrev T := encPair C (encPair C C)
private abbrev Ts := encList T

theorem encode_pair_poly : ComputableInPolyTime (fun p : (Lit×Lit)×Int=>encodePair p.1.1 p.1.2 p.2)
    (encPair (encPair L L) I) C := by
  let l := (fst (encPair L L) I).fst'
  let q := (fst (encPair L L) I).snd'
  let w := snd (encPair L L) I
  let x := l.fst'
  let y := q.fst'
  let sorted := (binary_le.comp (x.prod y)).ite_decide (x.prod y) (y.prod x)
  let signed := (beq l.snd' q.snd').ite w (intBin_neg.comp w)
  exact sorted.prod signed

theorem encode_row_poly : ComputableInPolyTime encodeRow W C := by
  let row := fst R I
  let l := listGetDWithInput row (const (encOut:=encUnary) 0) ((0,false):Lit)
  let q := listGetDWithInput row (const (encOut:=encUnary) 1) ((0,false):Lit)
  exact encode_pair_poly.comp ((l.prod q).prod (snd R I))

theorem is_binary_poly : ComputableInPolyTime isBinary W B :=
  beq ((length_list_binary L).comp (fst R I)) (const 2)

theorem couplings_poly : ComputableInPolyTime couplings Ws Cs := by
  let selected := filterWithInput (test:=fun (_ : WeightedFormula) r=>isBinary r)
    (id' (encIn:=Ws)) (is_binary_poly.comp (snd Ws W))
  exact (map encode_row_poly).comp selected

theorem pack_poly : ComputableInPolyTime pack Ws Ts :=
  TrianglePacking.selected_poly.comp couplings_poly

private theorem edge_list_poly : ComputableInPolyTime TrianglePacking.edges T Cs := by
  let tail := snd C (encPair C C)
  exact cons' (fst C (encPair C C)) (cons' tail.fst' (cons' tail.snd' (const [])))

private theorem lead_poly : ComputableInPolyTime
    (fun p : List TrianglePacking.Triangle×Coupling=>TrianglePacking.lead p.1 p.2)
    (encPair Ts C) (encOption T) := by
  let Y := encPair Ts C
  let hit := contains (edge_list_poly.comp (snd Y T)) (fst Y T).snd'
  exact findWithInput (test:=fun (p : List TrianglePacking.Triangle×Coupling) t=>
    (TrianglePacking.edges t).contains p.2) (fst Ts C) hit

private theorem penalty_poly : ComputableInPolyTime TrianglePacking.penalty C N :=
  binary_mul.comp ((const 2).prod (intBin_natAbs.comp (snd encKey I)))

private theorem min_poly {α : Type} {encoding : α ↪ List Bool} {x y : α→Nat}
    (a : ComputableInPolyTime x encoding N) (b : ComputableInPolyTime y encoding N) :
    ComputableInPolyTime (fun t=>min (x t) (y t)) encoding N := by
  simpa only [Nat.min_def,Function.comp_def] using (binary_le.comp (a.prod b)).ite_decide a b

private theorem lane_poly : ComputableInPolyTime TrianglePacking.lane T N := by
  let tail := snd C (encPair C C)
  exact min_poly (penalty_poly.comp (fst C (encPair C C)))
    (min_poly (penalty_poly.comp tail.fst') (penalty_poly.comp tail.snd'))

theorem baseline_poly : ComputableInPolyTime TrianglePacking.baseline Ts N :=
  binary_sum.comp (map lane_poly)

private theorem surcharge_poly : ComputableInPolyTime
    (fun p : List TrianglePacking.Triangle×Coupling=>TrianglePacking.surcharge p.1 p.2)
    (encPair Ts C) N := by
  let Y := encPair Ts C
  let used := optionMapWithInput (f:=fun (_ : List TrianglePacking.Triangle×Coupling) t=>TrianglePacking.lane t)
    lead_poly (lane_poly.comp (snd Y T))
  exact binary_sub' (penalty_poly.comp (snd Ts C)) (optionGetDWithInput used (const 0))

theorem conditional_debit_poly : ComputableInPolyTime
    (fun p : List TrianglePacking.Triangle×WeightedRow=>conditionalDebit p.1 p.2)
    (encPair Ts W) N :=
  binary_add' (baseline_poly.comp (fst Ts W))
    (surcharge_poly.comp ((fst Ts W).prod (encode_row_poly.comp (snd Ts W))))

theorem scaled_lower_poly : ComputableInPolyTime scaledLower Ws I :=
  intBin_add' (intBin_mul' (const 2) debit_poly)
    (intBin_natCast.comp (baseline_poly.comp pack_poly))

#print axioms pack_poly
#print axioms conditional_debit_poly
#print axioms scaled_lower_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleLower
