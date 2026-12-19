import ResidualProbeSharedSeedPairDoubleCoverRegionDiscover
import ResidualProbeSharedSeedPairDoubleCoverSurplusNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Z := encPair N (encPair Ns Ns)
private abbrev R := encPair N Z
private abbrev Q := encPair Es N
private abbrev O := encOption Q
private abbrev D := encPair Q Ns

theorem nonloop_names_poly : ComputableInPolyTime nonloopNames Es Ns := by
  let g := fst Es N
  let v := snd Es N
  have test : ComputableInPolyTime (fun p : Edges × Nat => !p.1.contains (p.2,p.2)) (encPair Es N) B :=
    bool_not.comp (contains g (v.prod v))
  exact filterWithInput (test := fun (g : Edges) v => !g.contains (v,v)) vertices_poly test

theorem prices_poly : ComputableInPolyTime prices Es Es := by
  let g := fst Es N
  let v := snd Es N
  let cost := paid_relaxation_poly.comp (g.prod Components.neighbors_poly)
  exact mapWithInput (f := fun g v => (v,paidRelaxation g (Pivot.neighbors g v))) nonloop_names_poly
    (v.prod (unary_to_binary.comp cost))

private theorem min_poly : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) E N := by
  let a := fst N N
  let b := snd N N
  exact ((binary_le' a b).ite a b).of_enc_eq (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h,Nat.min_eq_right (Nat.le_of_not_ge h)])

theorem least_price_poly : ComputableInPolyTime leastPrice Es N := by
  let costs := map (snd N N)
  let seed := binary_add' (binary_sum.comp costs) (const 1)
  exact foldl_of_bounded_growth costs seed min_poly (growth := 0) (fun before next => by
    simpa only [Nat.add_zero] using length_encNat_mono (min_le_left before next))

theorem cheapest_poly : ComputableInPolyTime cheapest Es (encOption E) := by
  let amount := least_price_poly.comp (fst Es E)
  let price := (snd Es E).snd'
  exact findWithInput (test := fun ps p => p.2 == leastPrice ps) id' (beq price amount)

theorem plan_poly : ComputableInPolyTime plan Es (encOption R) := by
  let g := fst Es E
  let p := snd Es E
  let size := unary_to_binary.comp ((length_list N).comp (vertices_poly.comp g))
  let margin := binary_sub' p.snd' size
  let found := recovered_block_poly.comp (g.prod p.fst')
  have result : ComputableInPolyTime (fun p : Edges × Price =>
      (p.2.2-(vertices p.1).length,recoveredBlock p.1 p.2.1)) (encPair Es E) R := margin.prod found
  let applyPrice := optionMapWithInput (f := fun g p => (p.2-(vertices g).length,recoveredBlock g p.1))
    (cheapest_poly.comp prices_poly) result
  exact (optionIsSome Tie.pick_poly).ite (const none) applyPrice

theorem surviving_poly : ComputableInPolyTime (fun p : Tie.FixedPoint.Query × List Nat => surviving p.1 p.2)
    D O := by
  let q := fst Q Ns
  let pins := snd Q Ns
  let size := unary_to_binary.comp ((length_list N).comp pins)
  let reduced := Components.drop_poly.comp (q.fst'.prod pins)
  let left := binary_sub' q.snd' size
  let enough := binary_le' size q.snd'
  let cost := unary_to_binary.comp (relaxation_poly.comp reduced)
  let good := bool_and' enough (binary_le' cost (binary_add' left left))
  exact (good.ite ((optionSome Q).comp (reduced.prod left)) (const none)).of_enc_eq
    (fun p => by
      by_cases affordable : p.2.length ≤ p.1.2 <;> simp [surviving,affordable,two_mul])

theorem prepare_poly : ComputableInPolyTime prepare Q (encOption (encPair O O)) := by
  let q := fst Q R
  let block := (snd Q R).snd'
  let side := surviving_poly.comp (q.prod block.snd'.fst')
  let head := surviving_poly.comp (q.prod block.snd'.snd')
  have build : ComputableInPolyTime (fun p : Tie.FixedPoint.Query × RegionPlan => children p.1 p.2.2)
      (encPair Q R) (encPair O O) := (side.prod head).of_enc_eq (fun _ => rfl)
  exact optionMapWithInput (f := fun (q : Tie.FixedPoint.Query) (p : RegionPlan) => children q p.2)
    (plan_poly.comp (fst Es N)) build

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
