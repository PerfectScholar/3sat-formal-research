import ResidualHornSharedProductCoordinateLift

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encSystem encEqn)
open SharedJoinHardness (Frames encFrames)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read_poly)

set_option maxHeartbeats 2700000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev H := encFrames
private abbrev L := encPair N B
private abbrev R := BatchBinary.encRow
private abbrev ON := encOption N
private abbrev O := encOption B
private abbrev Q := encPair (encPair G K) K
private abbrev A := encPair N R
private abbrev T := encPair R (encList A)
private abbrev F := encPair K B
private abbrev KG := encPair K G
private abbrev PairEnc := encPair N N
private abbrev Ps := encList PairEnc
private abbrev J := encPair G (encPair Ps G)

attribute [local irreducible] Conditioned.cutBasis in
theorem prepare_poly : ComputableInPolyTime prepare H Q := by
  have raw : ComputableInPolyTime (fun p : Frames => (p.2,coordinateNames p)) H (encPair G K) :=
    (snd C G).prod SharedQuadratic.coordinateNames_poly
  have free : ComputableInPolyTime (fun p : Frames => Conditioned.cutBasis p.2 (coordinateNames p)) H K :=
    Conditioned.cutBasis_poly.comp raw
  exact raw.prod free

private theorem chosen_poly : ComputableInPolyTime (fun q : Plan × Option Nat => chosen q.1 q.2) (encPair Q ON) G := by
  let data := fst (encPair Q ON) N
  let v := snd (encPair Q ON) N
  let yes := beq data.snd' ((optionSome N).comp v)
  let e := AffineClauseLearning.pin_poly.comp (v.prod yes)
  let pins := mapWithInput (f := fun (p : Plan × Option Nat) v => AffineClauseLearning.pin (v,p.2 == some v))
    (fst Q ON).snd' e
  exact listAppend' pins (fst Q ON).fst'.fst'

theorem point_poly : ComputableInPolyTime (fun p : Plan × Option Nat => point p.1 p.2) (encPair Q ON) R :=
  (SharedAffine.recover_poly G SharedAffine.askAffine_poly).comp (chosen_poly.prod (fst Q ON).fst'.snd')

theorem chart_poly : ComputableInPolyTime chart Q T := by
  let z := point_poly.comp (id'.prod (const (encOut := ON) none))
  let v := snd Q N
  let row := point_poly.comp ((fst Q N).prod ((optionSome N).comp v))
  let basis := mapWithInput (f := fun (p : Plan) j => (j,point p (some j))) (snd (encPair G K) K) (v.prod row)
  exact z.prod basis

private theorem form_poly : ComputableInPolyTime (fun p : Chart × Nat => form p.1 p.2) (encPair T N) F := by
  let source := fst T N
  let v := snd T N
  let zero := read_poly.comp (source.fst'.prod v)
  let data := fst (encPair T N) A
  let axis := snd (encPair T N) A
  let changes := bool_not.comp (beq (read_poly.comp (axis.snd'.prod data.snd')) (zero.comp data))
  let filterAxes := filterWithInput (test := fun (p : Chart × Nat) (q : Nat × Pins) =>
    (AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.read q.2 p.2) !=
    (AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.read p.1.1 p.2))
    source.snd' changes
  exact (((map (fst N R)).comp filterAxes).prod zero)

private theorem falsity_poly : ComputableInPolyTime (fun p : Chart × Literal Nat => falsity p.1 p.2) (encPair T L) F := by
  let c := fst T L
  let l := snd T L
  let fit := form_poly.comp (c.prod l.fst')
  exact (fit.fst'.prod (bool_xor.comp (fit.snd'.prod l.snd'))).of_enc_eq
    (fun _ => rfl)

private theorem cross_poly : ComputableInPolyTime (fun p : Names × Names => cross p.1 p.2) (encPair K K) K := by
  let args := fst (encPair K K) N
  let u := snd (encPair K K) N
  let x := (fst (encPair (encPair K K) N) N).snd'
  let y := snd (encPair (encPair K K) N) N
  let child := mapWithInput (f := fun (p : (Names × Names) × Nat) v => product p.2 v)
    args.snd' (SharedQuadratic.product_poly.comp (x.prod y))
  exact flatMapWithInput (f := fun (p : Names × Names) u => p.2.map (product u)) (fst K K) child

private theorem linear_poly : ComputableInPolyTime (fun p : Form => linearPart p.1 p.2) F K :=
  (snd K B).ite ((map SharedQuadratic.single_poly).comp (fst K B)) (const [])

private theorem multiply_poly : ComputableInPolyTime (fun p : Form × Form => multiply p.1 p.2) (encPair F F) E := by
  let f := fst F F
  let g := snd F F
  let mixed := cross_poly.comp (f.fst'.prod g.fst')
  let first := linear_poly.comp (f.fst'.prod g.snd')
  let second := linear_poly.comp (g.fst'.prod f.snd')
  have rhs := bool_and' f.snd' g.snd'
  exact (encAffineEquation_mk_polyTime N (listAppend' (listAppend' mixed first) second) rhs).of_enc_eq (fun _ => rfl)

private theorem unit_poly : ComputableInPolyTime unit F E :=
  encAffineEquation_mk_polyTime N ((map SharedQuadratic.single_poly).comp (fst K B)) (snd K B)

private theorem clause_poly : ComputableInPolyTime (fun p : Chart × Clause Nat => clause p.1 p.2) (encPair T R) E := by
  let t := fst T R
  let r := snd T R
  let first := falsity_poly.comp (t.prod (listGetDWithInput r (const 0) (0,false)))
  let second := falsity_poly.comp (t.prod (listGetDWithInput r (const 1) (0,false)))
  let one := beq ((length_list L).comp r) (const (encOut := U) 1)
  exact (((listIsEmpty (encA := L)).comp r).ite (const (⟨[],true⟩ : Eqn))
    (one.ite (unit_poly.comp first) (multiply_poly.comp (first.prod second)))).of_enc_eq
    (fun p => by rcases p with ⟨t, _ | ⟨l,_ | ⟨k,rest⟩⟩⟩ <;> simp [clause,Function.comp_apply])

theorem expanded_poly : ComputableInPolyTime expanded H G := by
  let input := encPair C T
  let row := clause_poly.comp ((fst input R).snd'.prod (snd input R))
  let output := mapWithInput (f := fun (p : CNF Nat × Chart) r => clause p.2 r) (fst C T) row
  let raw := output.comp ((fst C G).prod (chart_poly.comp prepare_poly))
  exact AffineRows.normalize_poly.comp ((AffineRows.labels_poly.comp raw).prod raw)

theorem kernel_poly : ComputableInPolyTime makeKernel H KG :=
  (XORSAT.computableInPolyTime_solve.comp (snd C G)).ite (prepare_poly.snd'.prod expanded_poly)
    (const (([],[⟨[],true⟩]) : Kernel))

theorem job_poly : ComputableInPolyTime job KG J := by
  let ps := ProductClosure.pairs_poly.comp (fst K G)
  let rules := flatMapWithInput (f := fun (_ : List ProductClosure.Pair) uv => ProductClosure.laws uv [])
    (id' (encIn := Ps)) (ProductClosure.laws_poly.comp
       ((snd Ps PairEnc).prod (const (encOut := encList (encPair B (encPair B B))) [])))
  exact (snd K G).prod (ps.prod ((AutarkyProfile.dedup_poly E).comp (rules.comp ps)))

theorem try_kernel_poly : ComputableInPolyTime tryKernel H O := by
  let guard := allWithInput (test := fun (_ : Frames) c => binaryCheck c) (fst C G)
    (SharedQuadratic.binaryCheck_poly.comp (snd H R))
  exact guard.ite (ProductClosure.decide_poly.comp (job_poly.comp kernel_poly)) (const none)

theorem solve_poly : ComputableInPolyTime solve H O :=
  (optionElimWithInput (body := fun (_ : Frames) b => some b)
    try_kernel_poly AliasQuotient.solve_poly ((optionSome B).comp (snd H B))).of_enc_eq
    (fun p => by cases h : tryKernel p <;> simp [solve,h])

theorem P_eq_NP_of_coordinate_kernel_solver (d : Kernel → Bool) (time : ComputableInPolyTime d KG B)
    (exactKernel : ∀ k, (d k = true ↔ RealModel k)) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let driver := d ∘ makeKernel ∘ AliasQuotient.normal
  apply SharedJoinHardness.P_eq_NP_of_compiled_frame_solver driver
    (time.comp (kernel_poly.comp AliasQuotient.normal_poly)) _ enc
  intro f _
  let p := SharedJoinHardness.summarize (SharedJoinHardness.encode f)
  have thin : Thin p.1 := SharedBinary.frame_binary 1 _
  have fit := (Frontier.iterate_exact (AliasQuotient.quotient_thin thin) (Frontier.size (AliasQuotient.quotient p))).1
  exact (exactKernel _).trans ((kernel_exact fit).trans (AliasQuotient.normal_exact thin))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates
