import ResidualProbeSharedSeedPairCoverLeafCredit
import ResidualProbeSharedSeedPairCoverRookDemandSharedNative
import ResidualProbeSharedSeedPairWeightedTwinsNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev OW := encOption W
private abbrev OB := encOption B
private abbrev Req := encPair W E
private abbrev D := encPair Es E

set_option maxHeartbeats 1700000

theorem lower_weight_poly : ComputableInPolyTime (fun p : Edges × Nat × Nat => lowerWeight p.1 p.2.1 p.2.2) D Es := by
  let ctx := fst D E
  let e := snd D E
  let amount := (beq e.fst' ctx.snd'.fst').ite (binary_sub' e.snd' ctx.snd'.snd') e.snd'
  exact mapWithInput (f := fun (p : Edges × Nat × Nat) e =>
    (e.1,if e.1 == p.2.1 then e.2-p.2.2 else e.2)) (fst Es E) (e.fst'.prod amount)

private theorem payment_poly : ComputableInPolyTime (fun p : Edges × Nat × Nat => payment p.1 p.2.1 p.2.2) D N := by
  let weights := fst Es E
  let names := snd Es E
  exact binary_min' (WeightedTwins.readWeight_poly.comp (weights.prod names.fst'))
    (WeightedTwins.readWeight_poly.comp (weights.prod names.snd'))

private theorem head_poly : ComputableInPolyTime (fun xs : List Nat => xs.headD 0) Ns N :=
  (listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 0) 0).of_enc_eq (fun xs => by cases xs <;> rfl)

theorem tip_at_poly : ComputableInPolyTime (fun p : Edges × Nat => tipAt p.1 p.2) (encPair Es N) (encOption N) := by
  let around := Components.neighbors_poly
  let near := head_poly.comp around
  let one := beq ((length_list N).comp around) (const (encOut := U) 1)
  let apart := bool_not.comp (beq (snd Es N) near)
  exact (bool_and' one apart).ite ((optionSome N).comp near) (const none)

theorem find_leaf_poly : ComputableInPolyTime findLeaf Es (encOption E) := by
  let ready := optionMapWithInput (f := fun (p : Edges × Nat) u => (p.2,u)) tip_at_poly
    ((fst (encPair Es N) N).snd'.prod (snd (encPair Es N) N))
  exact CoverEliminate.Order.Blocks.findSome_poly
    (offer := fun g v => (tipAt g v).map (v,·)) vertices_poly ready

attribute [local irreducible] payment findLeaf

theorem erase_leaf_poly : ComputableInPolyTime
    (fun p : WeightedQuery × (Nat × Nat) => eraseLeaf p.1 p.2.1 p.2.2) Req W := by
  let arg := fst W E
  let edge := snd W E
  let weights := arg.fst'.snd'
  let credit := payment_poly.comp (weights.prod edge)
  let drop := Components.drop_poly.comp (arg.fst'.fst'.prod (cons' edge.fst' (const [])))
  let updated := lower_weight_poly.comp (weights.prod (edge.snd'.prod credit))
  exact (drop.prod updated).prod (binary_sub' arg.snd' credit)

theorem take_step_poly : ComputableInPolyTime (fun p : WeightedQuery × (Nat × Nat) => takeStep p.1 p.2) Req OW := by
  let q := fst W E
  let amount := payment_poly.comp (q.fst'.snd'.prod (snd W E))
  have planned := (binary_le' amount q.snd').ite ((optionSome W).comp erase_leaf_poly) (const none)
  exact planned.of_enc_eq (fun p => by simp [takeStep])

theorem step_poly : ComputableInPolyTime step OW OW := by
  let found := find_leaf_poly.comp (fst (encPair Es Es) N).fst'
  have proceed : ComputableInPolyTime (fun q : WeightedQuery => (findLeaf q.1.1).elim (some q) (takeStep q)) W OW :=
    optionElimWithInput (body := takeStep) found (optionSome W) take_step_poly
  have run := optionElimWithInput (body := fun (_ : Option WeightedQuery) (q : WeightedQuery) =>
    (findLeaf q.1.1).elim (some q) (takeStep q)) (id' (encIn := OW))
    (const none) (proceed.comp (snd OW W))
  exact run.of_enc_eq (fun s => by cases s <;> rfl)

private theorem nat_length {a b : Nat} (h : a ≤ b) : (N a).length ≤ (N b).length := by
  exact length_encNat_mono h

theorem lower_weight_length (weights : Edges) (u credit : Nat) :
    (Es (lowerWeight weights u credit)).length ≤ (Es weights).length := by
  apply length_encList_map_le E E
  intro e _
  have less : (N (if e.1 == u then e.2-credit else e.2)).length ≤ (N e.2).length := by
    apply nat_length
    split
    · exact Nat.sub_le _ _
    · exact Nat.le_refl _
  simp only [length_encPair]
  omega

theorem erase_leaf_length (q : WeightedQuery) (v u : Nat) :
    (W (eraseLeaf q v u)).length ≤ (W q).length := by
  have edges : (Es (Pivot.drop q.1.1 [v])).length ≤ (Es q.1.1).length :=
    length_encList_sublist E List.filter_sublist
  have weights := lower_weight_length q.1.2 u (payment q.1.2 v u)
  have budget := nat_length (Nat.sub_le q.2 (payment q.1.2 v u))
  simp only [eraseLeaf,length_encPair]
  omega

theorem step_length (s : Option WeightedQuery) : (OW (step s)).length ≤ (OW s).length := by
  cases s with
  | none => exact Nat.le_refl _
  | some q =>
    cases found : findLeaf q.1.1 with
    | none => simp [step,found]
    | some e =>
      by_cases enough : payment q.1.2 e.1 e.2 ≤ q.2
      · simpa only [step,found,Option.bind_some,Option.elim_some,takeStep,enough,ite_true,
          encOption_some,List.length_cons,Nat.add_le_add_iff_right] using erase_leaf_length q e.1 e.2
      · simp [step,found,takeStep,enough,encOption_none,encOption_some]

theorem reduce_poly : ComputableInPolyTime reduce W OW := by
  have counts := (length_list E).comp (fst (encPair Es Es) N).fst'
  let initial := optionSome W
  exact (iterate_spec counts initial step_poly (fun q _ s => (OW s).length ≤ (OW (some q)).length)
    (fun _ => Nat.le_refl _) (fun _ _ s _ h => (step_length s).trans h)
    initial.polyBounded_length (fun _ _ _ _ h => h)).1

attribute [local irreducible] reduce RookDemandShared.solve

theorem solve_poly : ComputableInPolyTime solve W OB := by
  let data := snd W W
  let empty := (listIsEmpty' E).comp data.fst'.fst'
  let finish := empty.ite (const (some true)) (RookDemandShared.solve_poly.comp data)
  exact optionElimWithInput (body := fun (_ : WeightedQuery) rest =>
    if rest.1.1.isEmpty then some true else RookDemandShared.solve rest)
    reduce_poly (const (some false)) finish

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => RookDemandShared.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (found : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases new : solve q with
  | none => exact RookDemandShared.portfolio_exact (by simpa [portfolio,new] using found)
  | some v =>
    have eq : v = b := by simpa [portfolio,new] using found
    exact eq ▸ solve_exact new

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (old : RookDemandShared.portfolio k cap width q = some b) : portfolio k cap width q = some b := by
  cases new : solve q with
  | none => simpa [portfolio,new] using old
  | some v =>
    have eq := Bool.eq_iff_iff.mpr ((solve_exact new).trans (RookDemandShared.portfolio_exact old).symm)
    simp [portfolio,new,eq]

attribute [local irreducible] solve RookDemandShared.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W OB := by
  have build := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (RookDemandShared.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact build.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit
