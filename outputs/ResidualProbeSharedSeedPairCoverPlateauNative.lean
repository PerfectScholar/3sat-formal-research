import ResidualProbeSharedSeedPairCoverPlateauProbe

/-! The interior table is shared, and each boundary name contributes one cost check. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery readWeight)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair W Ns
private abbrev G := encPair Es Ns
private abbrev Item := encPair Ns N
private abbrev Rows := encList Item
private abbrev Prices := encPair Rows N
private abbrev Read := encPair Prices Ns
private abbrev Eval := encPair G Prices
private abbrev O := encPair E B
private abbrev Stock := encPair Eval N

set_option maxHeartbeats 1200000

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2)
      (encPair Es E) B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (e.snd'.prod e.fst'))

theorem inner_poly : ComputableInPolyTime (fun p : Edges × List Nat => inner p.1 p.2) G Es := by
  let sp := (fst G E).snd'
  let e := snd G E
  exact filterWithInput
    (test := fun (p : Edges × List Nat) e => p.2.contains e.1 && p.2.contains e.2)
    (fst Es Ns) (bool_and' (contains sp e.fst') (contains sp e.snd'))

theorem need_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => need p.1.1 p.1.2 p.2)
      (encPair G N) Ns := by
  let a := fst (encPair G N) N
  let x := snd (encPair G N) N
  exact filterWithInput
    (test := fun (p : (Edges × List Nat) × Nat) x => adjacent p.1.1 p.2 x)
    (fst G N).snd' (adjacent_poly.comp (a.fst'.fst'.prod (a.snd'.prod x)))

private theorem portScan_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => p.1.2.any (adjacent p.1.1 p.2))
      (encPair G N) B := by
  let a := fst (encPair G N) N
  let x := snd (encPair G N) N
  exact anyWithInput
    (test := fun (p : (Edges × List Nat) × Nat) x => adjacent p.1.1 p.2 x)
    (fst G N).snd' (adjacent_poly.comp (a.fst'.fst'.prod (a.snd'.prod x)))

theorem ports_poly : ComputableInPolyTime (fun p : Edges × List Nat => ports p.1 p.2) G Ns := by
  let ctx := fst G N
  let z := snd G N
  exact filterWithInput (test := fun (p : Edges × List Nat) z =>
    !p.2.contains z && p.2.any (adjacent p.1 z)) (vertices_poly.comp (fst Es Ns))
    (bool_and' (bool_not.comp (contains ctx.snd' z)) portScan_poly)

theorem allNeed_poly : ComputableInPolyTime (fun p : Edges × List Nat => allNeed p.1 p.2) G Ns := by
  let input := encPair G N
  let ctx := fst input N
  let z := snd input N
  have hit := anyWithInput (test := fun (p : (Edges × List Nat) × Nat) z => adjacent p.1.1 z p.2)
    (ports_poly.comp (fst G N)) (adjacent_poly.comp (ctx.fst'.fst'.prod (z.prod ctx.snd')))
  exact filterWithInput (test := fun (p : Edges × List Nat) x =>
    (ports p.1 p.2).any fun z => adjacent p.1 z x) (snd Es Ns) hit

theorem listScore_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => listScore p.1 p.2) G N := by
  let a := (fst G N).fst'
  let x := snd G N
  have read := mapWithInput (f := fun (p : Edges × List Nat) x => readWeight p.1 x)
    (snd Es Ns) (WeightedTwins.readWeight_poly.comp (a.prod x))
  exact binary_sum.comp read

theorem costRows_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => costRows cap p.1 p.2) R Rows := by
  let q := fst W Ns
  let xs := snd W Ns
  let table := q.fst'.snd'
  let localEdges := inner_poly.comp (q.fst'.fst'.prod xs)
  let choices := (Pendant.alternatives_poly cap).comp xs
  let pivot := fst R Ns
  let s := snd R Ns
  have accepted := filterWithInput (test := fun (p : WeightedQuery × List Nat) s =>
    Pendant.hits (inner p.1.1.1 p.2) s) choices (Pendant.hits_poly.comp ((localEdges.comp pivot).prod s))
  exact mapWithInput (f := fun (p : WeightedQuery × List Nat) s => (s,listScore p.1.1.2 s))
    accepted (s.prod (listScore_poly.comp ((table.comp pivot).prod s)))

theorem eligibleCosts_poly : ComputableInPolyTime
    (fun p : CostRows × List Nat => eligibleCosts p.1 p.2) (encPair Rows Ns) Ns := by
  let i := encPair Rows Ns
  let q := fst i Item
  let r := snd i Item
  let uri := encPair i Item
  have all := allWithInput (test := fun (p : (CostRows × List Nat) × (List Nat × Nat)) x =>
    p.2.1.contains x) q.snd' (contains (fst uri N).snd'.fst' (snd uri N))
  have filtered := filterWithInput (test := fun (p : CostRows × List Nat) r => p.2.all r.1.contains)
    (fst Rows Ns) all
  exact (map (snd Ns N)).comp filtered

theorem minFold_poly : ComputableInPolyTime (fun p : List Nat × Nat => minFold p.1 p.2)
    (encPair Ns N) N := by
  let a := fst N N
  let b := snd N N
  have minNative : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) E N := by
    apply ((binary_le' a b).ite a b).of_enc_eq
    intro p
    by_cases le : p.1 ≤ p.2
    · simp [le]
    · simp [le,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge le))]
  exact foldl_of_bounded_growth (fst Ns N) (snd Ns N) minNative
    (growth := 0) (fun a b => by simpa using length_encNat_mono (Nat.min_le_left a b))

theorem readCost_poly : ComputableInPolyTime (fun p : (CostRows × Nat) × List Nat =>
    readCost p.1.1 p.1.2 p.2) Read N := by
  let c := fst Prices Ns
  let f := snd Prices Ns
  exact minFold_poly.comp ((eligibleCosts_poly.comp (c.fst'.prod f)).prod c.snd')

attribute [local irreducible] need ports allNeed readCost costRows listScore

private theorem checkSingletons_poly : ComputableInPolyTime (fun p : Inputs × Nat =>
    (ports p.1.1.1 p.1.1.2).all fun z =>
      readCost p.1.2.1 p.1.2.2 (need p.1.1.1 p.1.1.2 z) == p.2) Stock B := by
  let p := fst Stock N
  let z := snd Stock N
  have ask := need_poly.comp ((p.fst'.fst').prod z)
  have cost := readCost_poly.comp (p.fst'.snd'.prod ask)
  exact allWithInput (test := fun (p : Inputs × Nat) z =>
      readCost p.1.2.1 p.1.2.2 (need p.1.1.1 p.1.1.2 z) == p.2)
    (ports_poly.comp (fst Eval N).fst') (beq cost p.snd')

private theorem highCost_poly : ComputableInPolyTime highCost Eval N :=
  readCost_poly.comp ((snd G Prices).prod (allNeed_poly.comp (fst G Prices)))

private theorem checkCosts_poly : ComputableInPolyTime checkCosts Stock O := by
  let prices := (fst Eval N).snd'
  have low := readCost_poly.comp (prices.prod (const []))
  exact (low.prod (snd Eval N)).prod checkSingletons_poly

attribute [local irreducible] highCost checkCosts

private theorem summarize_poly : ComputableInPolyTime summarize Eval O :=
  checkCosts_poly.comp ((id' (encIn := Eval)).prod highCost_poly)

private theorem prepare_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => prepare cap p.1 p.2) R Eval := by
  let q := fst W Ns
  let xs := snd W Ns
  have fallback := listScore_poly.comp (q.fst'.snd'.prod xs)
  exact (q.fst'.fst'.prod xs).prod ((costRows_poly cap).prod fallback)

attribute [local irreducible] summarize prepare

theorem observe_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => observe cap p.1 p.2) R O :=
  summarize_poly.comp (prepare_poly cap)

private theorem replacement_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => replacement p.1.1 p.1.2 p.2)
      (encPair G N) Es := by
  let base := fst G N
  let ctx := fst (encPair G N) N
  let z := snd (encPair G N) N
  have links := mapWithInput (f := fun (p : (Edges × List Nat) × Nat) z => (p.2,z))
    (ports_poly.comp base) (ctx.snd'.prod z)
  exact (listAppend E).comp ((Components.drop_poly.comp base).prod links)

private theorem emit_poly :
    ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × (Nat × Nat) =>
      if p.2.1 ≤ p.1.1.2 then reduced p.1.1 p.1.2 (p.1.2.headD 0) p.2.1 p.2.2
      else WeightedTwins.rejected) (encPair R E) W := by
  let input := fst R E
  let q := input.fst'
  let xs := input.snd'
  let costs := snd R E
  let lo := costs.fst'
  let hi := costs.snd'
  have r : ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × (Nat × Nat) =>
        p.1.2.headD 0) (encPair R E) N :=
    (listGetDWithInput xs (const (encOut := U) 0) (0 : Nat)).of_enc_eq
      (fun _ => congrArg N List.headD_eq_getD)
  have rep := replacement_poly.comp ((q.fst'.fst'.prod xs).prod r)
  have table := cons' (r.prod (binary_sub' hi lo)) q.fst'.snd'
  have result := (rep.prod table).prod (binary_sub' q.snd' lo)
  apply ((binary_le' lo q.snd').ite result (const (encOut := W) WeightedTwins.rejected)).of_enc_eq
  intro p
  by_cases h : p.2.1 ≤ p.1.1.2
  · simp [h,reduced,retable]
  · simp [h]

theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => offer cap p.1 p.2) R (encOption W) := by
  let count := (length_list N).comp (snd W Ns)
  have fit := bool_and' (unary_le' (const 2) count) (unary_le' count (const cap))
  let ctx := fst R O
  let obs := snd R O
  let accept := obs.snd'.ite ((optionSome W).comp (emit_poly.comp (ctx.prod obs.fst'))) (const none)
  have run := fit.ite (accept.comp (id'.prod (observe_poly cap))) (const none)
  have prepared := (fst W Ns).prod ((AutarkyProfile.dedup_poly N).comp (snd W Ns))
  exact run.comp prepared

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau
