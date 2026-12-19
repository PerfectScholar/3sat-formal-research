import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetwork
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev P := encList R
private abbrev S := encPair XORSAT.encoding C
private abbrev LayoutEnc := encPair Ss C
private abbrev Q := encPair C (encPair S Ns)
private abbrev O := encOption B
private abbrev OC := encOption C
private abbrev H := encPair R O
private abbrev RepliesEnc := encList H
private abbrev Rep := encPair Ns (encPair P P)
private abbrev RepList := encList Rep
private abbrev OR := encOption Rep
private abbrev Reports := encList OR
private abbrev BatchEnc := encPair C RepList
private abbrev OB := encOption BatchEnc
private abbrev PriceTable := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList PriceTable

set_option maxHeartbeats 1800000

theorem observe_poly (k cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Mixed × Names => observe k cap p.1 p.2.1 p.2.2) Q OR := by
  let root := fst C (encPair S Ns)
  let site := snd C (encPair S Ns)
  let listed := ProjectedPins.run_poly.comp ((root.prod (const (encOut := encUnary) cap)).prod site.snd')
  let input := encPair Q P
  let context := fst Q P
  let phases := snd Q P
  let saved := LocalRank.prepare_poly.comp context.snd'
  let reports := (LocalRank.replies_poly k).comp (saved.prod phases)
  let io := encPair input RepliesEnc
  let old := fst input RepliesEnc
  let seen := snd input RepliesEnc
  let checked := allWithInput (test := fun (_ : ((CNF Nat × Mixed × Names) × Phases) × Replies) r => r.2.isSome)
    seen ((snd io H).snd'.optionIsSome)
  let emit := (optionSome Rep).comp (old.fst'.snd'.snd'.prod
    (old.snd'.prod (LocalRank.positives_poly.comp seen)))
  have made : ComputableInPolyTime
      (fun p : (CNF Nat × Mixed × Names) × Phases =>
        let seen := replies k (prepare p.1.2.1 p.1.2.2) p.2
        if seen.all (fun r => r.2.isSome) then some (p.1.2.2,p.2,positives seen) else none)
      input OR := ((checked.ite emit (const none)).comp ((id' (encIn := input)).prod reports)).of_enc_eq
        (fun _ => by simp only [Function.comp_apply])
  refine (optionElimWithInput (body := fun (p : CNF Nat × Mixed × Names) phases =>
      let seen := replies k (prepare p.2.1 p.2.2) phases
      if seen.all (fun r => r.2.isSome) then some (p.2.2,phases,positives seen) else none)
    listed (const none) made).of_enc_eq ?_
  intro p
  unfold observe
  cases h : ProjectedPins.run (p.1,cap) p.2.2 <;>
    simp only [Function.comp_apply,h,Option.bind_none,Option.bind_some,Option.elim_none,Option.elim_some]

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem observe_site_poly (k cap : Nat) : ComputableInPolyTime
    (fun p : (Mixed × CNF Nat × Names) × Names => observeSite k cap p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair S (encPair C Ns)) Ns) OR := by
  let input := fst (encPair S (encPair C Ns)) Ns
  let b := snd (encPair S (encPair C Ns)) Ns
  let piece' := LocalRank.piece_poly.comp (input.fst'.prod b)
  let ports := boundary_poly.comp (input.snd'.snd'.prod b)
  have args : ComputableInPolyTime
      (fun p : (Mixed × CNF Nat × Names) × Names => (p.1.2.1,piece p.1.1 p.2,boundary p.1.2.2 p.2))
      (encPair (encPair S (encPair C Ns)) Ns) Q := input.snd'.fst'.prod (piece'.prod ports)
  exact ((observe_poly k cap).comp args).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem gather_poly (k cap : Nat) :
    ComputableInPolyTime (fun p : Mixed × Layout => gather k cap p.1 p.2) (encPair S LayoutEnc) Reports := by
  let input := fst (encPair S LayoutEnc) Ns
  let base := input.snd'.snd'
  let shared := (CNF.computableInPolyTime_distinctVars encNat).comp base
  have task : ComputableInPolyTime
      (fun p : (Mixed × Layout) × Names => ((p.1.1,p.1.2.2,p.1.2.2.distinctVars),p.2))
      (encPair (encPair S LayoutEnc) Ns) (encPair (encPair S (encPair C Ns)) Ns) :=
    (input.fst'.prod (base.prod shared)).prod (snd (encPair S LayoutEnc) Ns)
  have scan : ComputableInPolyTime (fun p : (Mixed × Layout) × Names =>
      observeSite k cap p.1.1 p.1.2.2 p.1.2.2.distinctVars p.2)
      (encPair (encPair S LayoutEnc) Ns) OR :=
    ((observe_site_poly k cap).comp task).of_enc_eq (fun _ => rfl)
  exact (mapWithInput (f := fun (p : Mixed × Layout) b => observeSite k cap p.1 p.2.2 p.2.2.distinctVars b)
    (snd S LayoutEnc).fst' scan).of_enc_eq (fun _ => rfl)

private theorem unwrap_poly : ComputableInPolyTime (Option.toList (α := Report)) OR RepList := by
  let item := snd OR Rep
  have emit : ComputableInPolyTime (fun p : Option Report × Report => [p.2]) (encPair OR Rep) RepList :=
    cons' item (const [])
  exact (optionElimWithInput (body := fun (_ : Option Report) r => [r]) id' (const []) emit).of_enc_eq
    (fun r => by cases r <;> rfl)

theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × List (Option Report) => finish p.1 p.2)
    (encPair C Reports) OB := by
  let rs := snd C Reports
  let check := allWithInput (test := fun (_ : CNF Nat × List (Option Report)) r => r.isSome)
    rs ((snd (encPair C Reports) OR).optionIsSome)
  have keep : ComputableInPolyTime (fun rs : List (Option Report) => rs.filterMap id) Reports RepList :=
    (flatMapWithInput (f := fun (_ : List (Option Report)) r => r.toList) id'
      (unwrap_poly.comp (snd Reports OR))).of_enc_eq (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  let result := (optionSome BatchEnc).comp ((fst C Reports).prod (keep.comp rs))
  exact (check.ite result (const none)).of_enc_eq (fun _ => by simp only [finish,Function.comp_apply])

theorem collect_poly (k cap : Nat) : ComputableInPolyTime (collect k cap) S OB := by
  let G := XORSAT.encoding
  let thin := (computableInPolyTime_all_length_le 2).comp (snd G C)
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let batch := (id' (encIn := S)).prod LocalRank.layout_poly
  let packed := finish_poly.comp ((snd S LayoutEnc).snd'.prod (gather_poly k cap))
  exact (thin.ite (live.ite (packed.comp batch) (const (some ([[]],[])))) (const none)).of_enc_eq (fun _ => rfl)

theorem key_poly : ComputableInPolyTime key R Ns := (map (fst N B)).comp (filter (snd N B))

theorem negative_poly : ComputableInPolyTime negative Rep P := by
  let query := fst Rep R
  exact filterWithInput (test := fun (p : Report) pins => !p.2.2.contains pins)
    (snd Ns (encPair P P)).fst' (bool_not.comp (contains query.snd'.snd' (snd Rep R)))

theorem penalty_poly : ComputableInPolyTime penalty Rep PriceTable :=
  (fst Ns (encPair P P)).prod ((map (key_poly.prod (const (encOut := N) 1))).comp negative_poly)

theorem clause_scope_poly : ComputableInPolyTime clauseScope R Ns :=
  (AutarkyProfile.dedup_poly N).comp (map (fst N B))

theorem clause_cost_poly :
    ComputableInPolyTime (fun p : Clause Nat × Names => clauseCost p.1 p.2) (encPair R Ns) N := by
  let value := contains (fst (encPair R Ns) N).snd' (snd (encPair R Ns) N)
  have solved : ComputableInPolyTime (fun p : Clause Nat × Names => p.1.eval p.2.contains)
      (encPair R Ns) B :=
    Clause.computableInPolyTime_eval (encV := encNat) (σ := fun p v => p.2.contains v) (fst R Ns) value
  exact solved.ite (const 0) (const 1)

theorem clause_table_poly : ComputableInPolyTime clauseTable R PriceTable :=
  CoverEliminate.tableOf_poly 2 clause_scope_poly clause_cost_poly

theorem prices_poly : ComputableInPolyTime prices BatchEnc Net :=
  listAppend' ((map clause_table_poly).comp (fst C RepList)) ((map penalty_poly).comp (snd C RepList))

theorem binary_finish_poly : ComputableInPolyTime binaryFinish BatchEnc OC := by
  have b : ComputableInPolyTime binary Rep OC := Context.summarize_poly
  let tables := (map b).comp (snd C RepList)
  exact Context.finish_poly.comp ((fst C RepList).prod tables)

theorem decide_poly (held width : Nat) : ComputableInPolyTime (decide held width) BatchEnc O := by
  let priceQuery := (const (encOut := N) 0).prod prices_poly
  let priceSolve := (CoverEliminate.Order.Interface.solve_poly held width).comp priceQuery
  let binarySolve := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd BatchEnc C))
  refine (optionElimWithInput (body := fun (_ : Batch) g => some (TwoSAT.solve g))
    binary_finish_poly priceSolve binarySolve).of_enc_eq ?_
  intro batch
  unfold decide
  cases binaryFinish batch <;> rfl

theorem attempt_poly (k cap held width : Nat) : ComputableInPolyTime (attempt k cap held width) S O := by
  refine (optionElimWithInput (body := fun (_ : Mixed) batch => decide held width batch)
    (collect_poly k cap) (const none) ((decide_poly held width).comp (snd S BatchEnc))).of_enc_eq ?_
  intro s
  unfold attempt
  cases collect k cap s <;> rfl

theorem solve_mixed_poly (k cap held width : Nat) : ComputableInPolyTime (solveMixed k cap held width) S O :=
  (BinaryTorsoPath.Mixed.orElse_poly (AffineRelativeBasis.solveRank_poly k)
    (attempt_poly k cap held width)).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (k cap held width : Nat) : ComputableInPolyTime (solveCNF k cap held width) C O := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) s => solveMixed k cap held width s)
    Affine.compile_poly (const none) ((solve_mixed_poly k cap held width).comp (snd C S))).of_enc_eq ?_
  intro f
  unfold solveCNF
  cases Affine.compile f <;> rfl

theorem from_sat_poly (k phases held width cap oldCap : Nat) :
    ComputableInPolyTime (fromSAT k phases held width cap oldCap) C O :=
  (BinaryTorsoPath.Mixed.orElse_poly (Horn.from_sat_poly cap oldCap)
    (solve_cnf_poly k phases held width)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
