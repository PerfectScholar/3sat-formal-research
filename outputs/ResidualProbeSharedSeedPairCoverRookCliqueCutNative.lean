import ResidualProbeSharedSeedPairCoverRookCliqueCut
import ResidualProbeSharedSeedPairCoverRookRecoverNative
import ResidualProbeSharedSeedPairCoverPlateauNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookCliqueCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (listScore_poly)
open CliqueRungs (edgeIn)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev C := encPair N E
private abbrev L := encList C
private abbrev O := encOption N
private abbrev OB := encOption B
private abbrev W := encPair (encPair Es Es) N
private abbrev G := encPair Es Ns
private abbrev T := encPair W (encPair Ns L)

set_option maxHeartbeats 2000000

theorem clique_poly : ComputableInPolyTime (fun p : Edges × List Nat => clique p.1 p.2) G B := by
  let row := encPair G N
  let x := fst row N
  let y := snd row N
  let meet := CliqueRungs.edgeIn_poly.comp (x.fst'.fst'.prod (x.snd'.prod y))
  have scan := allWithInput (test := fun (p : (Edges × List Nat) × Nat) y =>
    (p.2 == y) || edgeIn p.1.1 (p.2,y)) (fst G N).snd' (bool_or' (beq x.snd' y) meet)
  exact allWithInput (test := fun (p : Edges × List Nat) x =>
    p.2.all (fun y => (x == y) || edgeIn p.1 (x,y))) (snd Es Ns) scan

theorem choices_poly : ComputableInPolyTime choices Ns (encList O) :=
  cons' (const none) (map (optionSome N))

theorem outside_poly : ComputableInPolyTime
    (fun p : (Edges × List Nat) × Option Nat => outside p.1.1 p.1.2 p.2) (encPair G O) Ns := by
  let input := encPair G O
  let ctx := fst input N
  let x := snd input N
  let near := Components.neighbors_poly.comp (ctx.fst'.fst'.prod x)
  let test := bool_not.comp (contains (fst (encPair input N) N).fst'.fst'.snd' (snd (encPair input N) N))
  have scan := filterWithInput (test := fun (p : ((Edges × List Nat) × Option Nat) × Nat) v =>
    !p.1.1.2.contains v) near test
  exact optionElimWithInput (body := fun (p : (Edges × List Nat) × Option Nat) x =>
    (Pivot.neighbors p.1.1 x).filter (fun y => !p.1.2.contains y)) (snd G O) (const []) scan

theorem paid_poly : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Option Nat => paid p.1.1 p.1.2 p.2) (encPair (encPair Ns Ns) O) Ns := by
  let input := encPair (encPair Ns Ns) O
  let ctx := fst input N
  let opt := (optionSome N).comp (snd input N)
  have left := filterWithInput (test := fun (p : (List Nat × List Nat) × Option Nat) v => some v != p.2)
    (fst (encPair Ns Ns) O).fst' (bool_not.comp (beq opt ctx.snd'))
  exact (AutarkyProfile.dedup_poly N).comp (listAppend' left (fst (encPair Ns Ns) O).snd')

theorem loopFree_poly : ComputableInPolyTime
    (fun p : Edges × Option Nat => loopFree p.1 p.2) (encPair Es O) B := by
  let input := encPair Es O
  let v := snd input N
  have test := bool_not.comp (CliqueRungs.edgeIn_poly.comp ((fst input N).fst'.prod (v.prod v)))
  exact optionElimWithInput (body := fun (p : Edges × Option Nat) v => !edgeIn p.1 (v,v))
    (snd Es O) (const true) test

theorem clip_poly : ComputableInPolyTime
    (fun p : RookLayout.Layout × List Nat => clip p.1 p.2) (encPair L Ns) L := by
  let ctx := fst (encPair L Ns) C
  let x := snd (encPair L Ns) C
  exact filterWithInput (test := fun (p : RookLayout.Layout × List Nat) x => !p.2.contains x.1)
    (fst L Ns) (bool_not.comp (contains ctx.snd' x.fst'))

attribute [local irreducible] paid outside loopFree clip RookLayout.solve RookRecovery.recover

theorem branch_poly : ComputableInPolyTime
    (fun p : (WeightedQuery × List Nat × RookLayout.Layout) × Option Nat => decideBranch p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair T O) B := by
  let ctx := fst T O
  let omitted := snd T O
  let g := ctx.fst'.fst'.fst'
  let weights := ctx.fst'.fst'.snd'
  let budget := ctx.fst'.snd'
  let cut := ctx.snd'.fst'
  let layout := ctx.snd'.snd'
  let force := outside_poly.comp ((g.prod cut).prod omitted)
  let charges := paid_poly.comp ((cut.prod force).prod omitted)
  let cost := listScore_poly.comp (weights.prod charges)
  let edges := Components.drop_poly.comp ((Components.drop_poly.comp (g.prod cut)).prod force)
  let next := (edges.prod weights).prod (binary_sub' budget cost)
  let small := clip_poly.comp (layout.prod force)
  let result := optionGetDWithInput (RookLayout.solve_poly.comp (next.prod small)) (const false)
  exact bool_and' (loopFree_poly.comp (g.prod omitted)) (bool_and' (binary_le' cost budget) result)

theorem prepare_poly : ComputableInPolyTime prepare Es (encOption L) := by
  let graph := fst Es L
  let dense := RookLayout.dense_poly.comp (snd Es L)
  let check := RookLayout.check_poly.comp (graph.prod dense)
  have run := optionElimWithInput (body := fun g cs =>
    if RookLayout.check g (RookLayout.dense cs) then some (RookLayout.dense cs) else none)
    RookRecovery.recover_poly (const none) (check.ite ((optionSome L).comp dense) (const none))
  exact run.of_enc_eq (fun g => by cases h : RookRecovery.recover g <;> simp [prepare,h])

attribute [local irreducible] prepare decideBranch

theorem attempt_poly : ComputableInPolyTime (fun p : WeightedQuery × List Nat => attempt p.1 p.2)
    (encPair W Ns) OB := by
  let input := encPair W Ns
  let ctx := fst input L
  let graphCut := (fst W Ns).fst'.fst'.prod (snd W Ns)
  let found := prepare_poly.comp (Components.drop_poly.comp graphCut)
  let plan := ctx.fst'.prod (ctx.snd'.prod (snd input L))
  have run := anyWithInput (test := fun (p : WeightedQuery × List Nat × RookLayout.Layout) omitted =>
    decideBranch p.1 p.2.1 p.2.2 omitted) (choices_poly.comp (snd W (encPair Ns L)).fst') branch_poly
  let mapResult := optionMapWithInput (f := fun (p : WeightedQuery × List Nat) cs =>
    (choices p.2).any (decideBranch p.1 p.2 cs)) found (run.comp plan)
  exact (clique_poly.comp graphCut).ite mapResult (const none)

theorem cuts_poly : ComputableInPolyTime cuts Es (encList Ns) := by
  let singles := (map (cons' (id' (encIn := N)) (const ([] : List Nat)))).comp vertices_poly
  exact cons' (const []) (listAppend' singles RookRecovery.stars_poly)

theorem solve_poly : ComputableInPolyTime solve W OB :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := attempt)
    (cuts_poly.comp (fst (encPair Es Es) N).fst') attempt_poly

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => CliqueRungs.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases h : solve q with
  | none => exact CliqueRungs.portfolio_exact (by simpa [portfolio,h] using answer)
  | some a =>
    have equal : a = b := by simpa [portfolio,h] using answer
    exact solve_exact (equal ▸ h)

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (answer : RookRecovery.portfolio k cap width q = some b) : portfolio k cap width q = some b := by
  cases h : solve q with
  | some a =>
    have eq := Bool.eq_iff_iff.mpr ((solve_exact h).trans (RookRecovery.portfolio_exact answer).symm)
    simp [portfolio,h,eq]
  | none =>
    have oldNone : RookRecovery.solve q = none := by
      cases old : RookRecovery.solve q with
      | none => rfl
      | some b =>
        have ok := (RookRecovery.solve_recognizes q).mp (by simp [old])
        obtain ⟨cs,fit⟩ := ok
        have rest : Pivot.drop q.1.1 [] = q.1.1 := by simp [Pivot.drop]
        have available := (solve_recognizes q).mpr ⟨[],by simp [cuts],rfl,cs,rest.symm ▸ fit⟩
        simp [h] at available
    simpa [portfolio,h] using (show CliqueRungs.portfolio k cap width q = some b by
      simpa [RookRecovery.portfolio,oldNone] using answer)

attribute [local irreducible] solve CliqueRungs.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W OB := by
  have branch := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (CliqueRungs.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact branch.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookCliqueCut
