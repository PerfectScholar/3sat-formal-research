import ResidualOppositeBinaryBalanceFeedbackSolve

namespace CanonicalResidual.OppositeBinaryBalance.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 8200
set_option maxHeartbeats 2350000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Names := encList N
private abbrev E := encPair N N
private abbrev T := encPair E B
private abbrev K := encList T
private abbrev G := XORSAT.encoding
private abbrev Q := encQuery
private abbrev S := encPair K B
private abbrev Test := encPair Q T
private abbrev Ans := encOption B

theorem parityRow_poly : ComputableInPolyTime parityRow T (encAffineEquation N) := by
  let uv := fst E B
  let ns := cons' uv.fst' (cons' uv.snd' (const ([] : List Nat)))
  exact encAffineEquation_mk_polyTime N ns (snd E B)

theorem oppositeRow_poly : ComputableInPolyTime oppositeRow T (encAffineEquation N) :=
  parityRow_poly.comp ((fst E B).prod (bool_not.comp (snd E B)))

theorem earlier_poly : ComputableInPolyTime earlier (encPair C N) Names := by
  let ctx := encPair C N
  let test := binary_lt' (fst ctx N).snd' (snd ctx N)
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C N)
  exact filterWithInput (test := fun (p : CNF Nat × Nat) v => Decidable.decide (p.2 < v)) names test

theorem targetsFrom_poly : ComputableInPolyTime targetsFrom (encPair C N) K := by
  let env := encPair C N
  let edge := (fst env N).snd'.prod (snd env N)
  let one := edge.prod (const (encOut := B) false)
  let two := edge.prod (const (encOut := B) true)
  let pack := cons' one (cons' two (const ([] : Pending)))
  exact flatMapWithInput (f := fun (p : CNF Nat × Nat) v => [((p.2,v),false),((p.2,v),true)])
    earlier_poly pack

theorem catalogue_poly : ComputableInPolyTime catalogue C K :=
  flatMapWithInput (f := fun (f : CNF Nat) u => targetsFrom (f,u))
    (CNF.computableInPolyTime_distinctVars N) targetsFrom_poly

theorem learned_poly : ComputableInPolyTime learned (encPair C K) G := by
  let env := encPair C K
  let known := contains (fst env T).snd' (snd env T)
  let unseen := filterWithInput (test := fun (p : CNF Nat × Pending) t => !p.2.contains t)
    (catalogue_poly.comp (fst C K)) (bool_not.comp known)
  exact (map parityRow_poly).comp unseen

theorem queryWith_poly : ComputableInPolyTime queryWith (encPair Q K) Q := by
  let p := fst Q K
  let new := learned_poly.comp (p.snd'.prod (snd Q K))
  exact (listAppend' new p.fst').prod p.snd'

theorem known_poly : ComputableInPolyTime known (encPair G T) B := by
  let test := cons' (oppositeRow_poly.comp (snd G T)) (fst G T)
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp test)

theorem excluded_poly : ComputableInPolyTime excluded Test B := by
  let q := fst Q T
  let tag := snd Q T
  let input := q.prod tag.fst'
  let check (a b : Bool) := (phaseImpossible_poly a b).comp input
  exact tag.snd'.ite (bool_and' (check false false) (check true true))
    (bool_and' (check false true) (check true false))

theorem offer_poly : ComputableInPolyTime offer Test B := by
  let board := (fst Q T).fst'.prod (snd Q T)
  exact (known_poly.comp board).ite (const true) excluded_poly

attribute [local irreducible] queryWith offer

theorem step_poly : ComputableInPolyTime (fun p : Query × Pending => step p.1 p.2) (encPair Q K) K := by
  let env := encPair Q K
  have test : ComputableInPolyTime (fun p : (Query × Pending) × Target => !offer (p.1.1,p.2))
      (encPair env T) B :=
    bool_not.comp (offer_poly.comp ((fst env T).fst'.prod (snd env T)))
  let remaining := filterWithInput (test := fun (p : Query × Pending) t => !offer (p.1,t))
    (snd Q K) test
  exact (remaining.comp (queryWith_poly.prod (snd Q K))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] step

theorem advance_poly : ComputableInPolyTime (fun p : Query × State => advance p.1 p.2) (encPair Q S) S := by
  let old := snd Q S
  let remainder := old.fst'
  let next := step_poly.comp ((fst Q S).prod remainder)
  let compare := (fst K K).prod (beq (fst K K) (snd K K))
  exact old.snd'.ite old (compare.comp (next.prod remainder))

theorem fastClose_poly : ComputableInPolyTime fastClose Q K := by
  let cat := catalogue_poly.comp (snd G C)
  let init := cat.prod (const (encOut := B) false)
  let fuel := (length_list T).comp cat
  have budget := ((PolyBounded.const 4).mul cat.polyBounded_length).add (PolyBounded.const 3)
  have encoded (q : Query) (i : Nat) (_ : i ≤ (catalogue q.2).length) :
      (S ((advance q)^[i] (catalogue q.2,false))).length ≤ 4*(K (catalogue q.2)).length+3 := by
    let state := (advance q)^[i] (catalogue q.2,false)
    have part := length_encList_sublist T (iterate_sublist q (catalogue q.2) i)
    rw [← (advance_exact q (catalogue q.2) i).1] at part
    change (K state.1).length ≤ (K (catalogue q.2)).length at part
    change (S state).length ≤ _
    have one : (B state.2).length = 1 := by cases state.2 <;> rfl
    rw [length_encPair,one]
    omega
  have loop := iterateWith (step := advance) (id' (encIn := Q)) fuel init advance_poly budget encoded
  exact (fst K B).comp loop

theorem snapshot_poly : ComputableInPolyTime snapshot Q Q :=
  queryWith_poly.comp (id'.prod fastClose_poly)

theorem closedRows_poly : ComputableInPolyTime closedRows Q Q :=
  RankOneClosure.close_poly.comp snapshot_poly

theorem decide_poly : ComputableInPolyTime decide Q Ans := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  exact (live.ite SeedBinary.solve_poly (const (some false))).comp closedRows_poly

theorem run_poly : ComputableInPolyTime run C Ans := by
  let asQuery := (const (encOut := G) ([] : Equations)).prod (id' (encIn := C))
  exact orElse_poly CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.run_poly (decide_poly.comp asQuery)

end CanonicalResidual.OppositeBinaryBalance.Feedback
