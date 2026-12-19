import ResidualOppositeBinaryBalanceSlice

namespace CanonicalResidual.OppositeBinaryBalance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice_poly)

set_option maxRecDepth 7200
set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encPair N N
private abbrev EL := encList E
private abbrev V := encList N
private abbrev BK := encPair EL EL
private abbrev D := encPair V V
private abbrev G := XORSAT.encoding
private abbrev Q := encQuery
private abbrev P := encPair Q E

theorem endpoints_poly : ComputableInPolyTime endpoints EL V := by
  let e := snd EL E
  let pair := cons' e.fst' (cons' e.snd' (const ([] : List Nat)))
  exact flatMapWithInput (f := fun (_ : Edges) e => [e.1,e.2]) id' pair

theorem degrees_poly : ComputableInPolyTime degrees BK D :=
  (endpoints_poly.comp (fst EL EL)).prod (endpoints_poly.comp (snd EL EL))

private theorem count_poly : ComputableInPolyTime (fun p : List Nat × Nat => p.1.count p.2)
    (encPair V N) U := by
  let env := encPair V N
  let eq := beq (snd env N) (fst env N).snd'
  let kept := filterWithInput (test := fun (p : List Nat × Nat) v => v == p.2) (fst V N) eq
  exact ((length_list N).comp kept).of_enc_eq fun p => by rw [List.count_eq_length_filter]; rfl

theorem sameDegree_poly : ComputableInPolyTime (fun p : (List Nat × List Nat) × Nat => sameDegree p.1 p.2)
    (encPair D N) B := by
  let p := fst D N
  let v := snd D N
  exact beq (count_poly.comp (p.fst'.prod v)) (count_poly.comp (p.snd'.prod v))

theorem eligible_poly : ComputableInPolyTime (fun p : (List Nat × List Nat) × Edge => eligible p.1 p.2)
    (encPair D E) B := by
  let p := fst D E
  let e := snd D E
  exact bool_and' (sameDegree_poly.comp (p.prod e.fst')) (sameDegree_poly.comp (p.prod e.snd'))

theorem trim_poly : ComputableInPolyTime trim BK BK := by
  let env := encPair D BK
  let test := eligible_poly.comp ((fst env E).fst'.prod (snd env E))
  let p := snd D BK
  let yes := filterWithInput (test := fun (p : (List Nat × List Nat) × Bank) e => eligible p.1 e) p.fst' test
  let no := filterWithInput (test := fun (p : (List Nat × List Nat) × Bank) e => eligible p.1 e) p.snd' test
  exact (yes.prod no).comp (degrees_poly.prod id')

theorem close_poly : ComputableInPolyTime close BK BK := by
  let fuel := unary_add' ((length_list E).comp (fst EL EL)) ((length_list E).comp (snd EL EL))
  let init := id' (encIn := BK)
  have cap (p : Bank) (i : Nat) (_ : i ≤ p.1.length+p.2.length) :
      (BK (trim^[i] p)).length ≤ (BK p).length := by
    have pos := length_encList_sublist E (iterate_sublist p i).1
    have neg := length_encList_sublist E (iterate_sublist p i).2
    change (EL (trim^[i] p).1).length ≤ (EL p.1).length at pos
    change (EL (trim^[i] p).2).length ≤ (EL p.2).length at neg
    rw [length_encPair,length_encPair]
    omega
  exact iterateWith (step := fun (_ : Bank) s => trim s) init fuel init
    (trim_poly.comp (snd BK BK)) init.polyBounded_length cap

theorem row_poly (s : Bool) : ComputableInPolyTime (row s) E R := by
  let first := (fst N N).prod (const s (encOut := B))
  let second := (snd N N).prod (const s (encOut := B))
  exact cons' first (cons' second (const ([] : Clause Nat)))

theorem clauses_poly : ComputableInPolyTime clauses BK C :=
  listAppend' ((map (row_poly true)).comp (fst EL EL)) ((map (row_poly false)).comp (snd EL EL))

theorem equation_poly : ComputableInPolyTime equation E (encAffineEquation N) := by
  let vars := cons' (fst N N) (cons' (snd N N) (const ([] : List Nat)))
  exact encAffineEquation_mk_polyTime N vars (const true)

theorem parity_poly : ComputableInPolyTime parity BK G :=
  (map equation_poly).comp (listAppend' (fst EL EL) (snd EL EL))

theorem endpointsOf_poly : ComputableInPolyTime endpointsOf R E := by
  let r := id' (encIn := R)
  let x := (listGetDWithInput r (const 0) (0,false)).fst'
  let y := (listGetDWithInput r (const 1) (0,false)).fst'
  exact x.prod y

theorem read_poly (s : Bool) : ComputableInPolyTime (read s) R EL :=
  (beq id' ((row_poly s).comp endpointsOf_poly)).ite (cons' endpointsOf_poly (const ([] : Edges)))
    (const ([] : Edges))

theorem collect_poly : ComputableInPolyTime collect C BK := by
  let sign (s : Bool) : ComputableInPolyTime (fun f : CNF Nat => f.flatMap (read s)) C EL :=
    flatMapWithInput (f := fun (_ : CNF Nat) r => read s r) id' ((read_poly s).comp (snd C R))
  exact (sign true).prod (sign false)

theorem learn_poly : ComputableInPolyTime learn C G := parity_poly.comp (close_poly.comp collect_poly)

theorem keepUncovered_poly : ComputableInPolyTime keepUncovered (encPair C C) C := by
  let env := encPair C C
  let known := contains (fst env R).snd' (snd env R)
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => !p.2.contains r)
    (fst C C) (bool_not.comp known)

theorem replace_poly : ComputableInPolyTime replace (encPair Q BK) Q := by
  let original := fst Q BK
  let bank := snd Q BK
  let chart := listAppend' (parity_poly.comp bank) original.fst'
  let outside := keepUncovered_poly.comp (original.snd'.prod (clauses_poly.comp bank))
  exact chart.prod outside

theorem augment_poly : ComputableInPolyTime augment Q Q :=
  replace_poly.comp (id'.prod (close_poly.comp (collect_poly.comp (snd G C))))

theorem pairSlice_poly (a b : Bool) : ComputableInPolyTime (fun p : Query × Edge => pairSlice p.1 p.2 a b) P Q := by
  let root := fst Q E
  let uv := snd Q E
  let first := (slice_poly a).comp (root.prod uv.fst')
  let second := (slice_poly b).comp (first.prod uv.snd')
  exact augment_poly.comp second

theorem settle_poly : ComputableInPolyTime settle Q Q :=
  RankOneClosure.close_poly.comp (Implication.strengthen_poly.comp
    (MinimumClause.normalize_poly.comp RankOneClosure.close_poly))

theorem phaseImpossible_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Query × Edge => phaseImpossible p.1 p.2 a b) P B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp ((fst G C).comp (settle_poly.comp (pairSlice_poly a b))))

end CanonicalResidual.OppositeBinaryBalance
