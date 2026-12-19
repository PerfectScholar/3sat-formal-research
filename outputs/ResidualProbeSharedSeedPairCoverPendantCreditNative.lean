import ResidualProbeSharedSeedPairCoverPendantCreditEntry
import ResidualProbeSharedSeedPairCoverLeafCreditNative
import ResidualProbeSharedSeedPairCoverAdditiveNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (need ports inner listScore_poly inner_poly need_poly ports_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := encList (encPair N E)
private abbrev P := encList (encPair Es (encPair Ns L))
private abbrev W := encPair (encPair Es Es) N
private abbrev Q := encPair N Ns
private abbrev M := encPair Q E
private abbrev OM := encOption M
private abbrev OW := encOption W
private abbrev OB := encOption B
private abbrev S := encPair W Q
private abbrev T := encPair W M
private abbrev D := encPair Es (encPair N E)

set_option maxHeartbeats 1900000

theorem discount_poly : ComputableInPolyTime (fun p : Edges × Nat × Nat × Nat => discount p.1 p.2.1 p.2.2.1 p.2.2.2)
    D N := by
  let data := snd Es (encPair N E)
  let spread := binary_sub' data.snd'.snd' data.snd'.fst'
  let weight := WeightedTwins.readWeight_poly.comp ((fst Es (encPair N E)).prod data.fst')
  exact binary_min' spread weight

theorem payment_poly : ComputableInPolyTime (fun p : Edges × Nat × Nat × Nat => payment p.1 p.2.1 p.2.2.1 p.2.2.2) D N :=
  binary_add' (snd Es (encPair N E)).snd'.fst' discount_poly

attribute [local irreducible] discount payment RookNestedCut.replay RookNestedCut.compile

theorem contract_poly : ComputableInPolyTime (fun p : WeightedQuery × Offer => contract p.1 p.2.1.2 p.2.1.1 p.2.2.1 p.2.2.2)
    T W := by
  let q := fst W M
  let data := snd W M
  let g := q.fst'.fst'
  let w := q.fst'.snd'
  let root := data.fst'.fst'
  let request := w.prod (root.prod data.snd')
  let cut := Components.drop_poly.comp (g.prod data.fst'.snd')
  let adjusted := LeafCredit.lower_weight_poly.comp (w.prod (root.prod (discount_poly.comp request)))
  exact (cut.prod adjusted).prod (binary_sub' q.snd' (payment_poly.comp request))

theorem conditioned_price_poly : ComputableInPolyTime (fun p : RookNestedCut.Plan × Edges × List Nat =>
    conditionedPrice p.1 p.2.1 p.2.2) (encPair P (encPair Es Ns)) N := by
  let q := snd P (encPair Es Ns)
  let w := q.fst'
  let pins := (AutarkyProfile.dedup_poly N).comp q.snd'
  let charge := listScore_poly.comp (w.prod pins)
  let rest := RookNestedCut.replay_poly.comp ((fst P (encPair Es Ns)).prod (w.prod pins))
  exact binary_add' charge rest

attribute [local irreducible] conditionedPrice

theorem price_plan_poly : ComputableInPolyTime (fun p : (WeightedQuery × Nat × List Nat) × RookNestedCut.Plan =>
    pricePlan p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair S P) M := by
  let ctx := fst S P
  let weights := ctx.fst'.fst'.snd'
  let region := ctx.snd'.snd'
  let u := ctx.snd'.fst'
  let pins := need_poly.comp ((ctx.fst'.fst'.fst'.prod region).prod u)
  let ps := snd S P
  let low := conditioned_price_poly.comp (ps.prod (weights.prod (const ([] : List Nat))))
  let high := conditioned_price_poly.comp (ps.prod (weights.prod pins))
  exact ctx.snd'.prod (low.prod high)

attribute [local irreducible] pricePlan

theorem summarize_poly : ComputableInPolyTime (fun p : WeightedQuery × Nat × List Nat =>
    summarize p.1 p.2.1 p.2.2) S OM := by
  let data := snd W Q
  let graphRegion := (fst W Q).fst'.fst'.prod data.snd'
  let outside := ports_poly.comp graphRegion
  let root := cons' data.fst' (const ([] : List Nat))
  let available := RookNestedCut.compile_poly.comp (inner_poly.comp graphRegion)
  have ready := optionMapWithInput (f := fun (p : WeightedQuery × Nat × List Nat) ps =>
    pricePlan p.1 p.2.1 p.2.2 ps) available price_plan_poly
  exact (beq outside root).ite ready (const none)

attribute [local irreducible] CoverAdditive.parts

theorem regions_poly : ComputableInPolyTime (fun p : Edges × Nat => regions p.1 p.2)
    (encPair Es N) (encList Ns) := by
  let data := encPair Es N
  let chosen := (fst data N).snd'
  let v := snd data N
  have active : ComputableInPolyTime (fun p : Edges × Nat => (vertices p.1).filter fun v => v != p.2) data Ns :=
    filterWithInput (test := fun (p : Edges × Nat) v => v != p.2)
    (vertices_poly.comp (fst Es N)) (bool_not.comp (beq v chosen))
  have prepared : ComputableInPolyTime (fun p : Edges × Nat => (p.1,(vertices p.1).filter fun v => v != p.2))
      data (encPair Es Ns) := (fst Es N).prod active
  exact (CoverAdditive.parts_poly.comp prepared).of_enc_eq (fun _ => rfl)

attribute [local irreducible] summarize

theorem at_root_poly : ComputableInPolyTime (fun p : WeightedQuery × Nat => atRoot p.1 p.2) (encPair W N) OM := by
  let K := encPair W N
  let p := fst K Ns
  let region := snd K Ns
  let candidates := regions_poly.comp ((fst W N).fst'.fst'.prod (snd W N))
  exact CoverEliminate.Order.Blocks.findSome_poly (offer := fun (p : WeightedQuery × Nat) xs => summarize p.1 p.2 xs)
    candidates (summarize_poly.comp (p.fst'.prod (p.snd'.prod region)))

theorem discover_poly : ComputableInPolyTime discover W OM :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := atRoot)
    (vertices_poly.comp (fst (encPair Es Es) N).fst') at_root_poly

theorem commit_poly : ComputableInPolyTime (fun p : WeightedQuery × Offer => commit p.1 p.2) T OW := by
  let q := fst W M
  let data := snd W M
  let price := payment_poly.comp (q.fst'.snd'.prod (data.fst'.fst'.prod data.snd'))
  have proceed := (binary_le' price q.snd').ite ((optionSome W).comp contract_poly) (const none)
  exact proceed.of_enc_eq (fun p => by simp [commit])

attribute [local irreducible] discover

theorem step_poly : ComputableInPolyTime step OW OW := by
  have branch : ComputableInPolyTime (fun q : WeightedQuery => (discover q).elim (some q) (commit q)) W OW :=
    optionElimWithInput (body := commit) discover_poly (optionSome W) commit_poly
  have run := optionElimWithInput (body := fun (_ : Option WeightedQuery) (q : WeightedQuery) =>
    (discover q).elim (some q) (commit q)) (id' (encIn := OW)) (const none) (branch.comp (snd OW W))
  exact run.of_enc_eq (fun s => by cases s <;> rfl)

theorem contract_length (q : WeightedQuery) (xs : List Nat) (u lo hi : Nat) :
    (W (contract q xs u lo hi)).length ≤ (W q).length := by
  have edges : (Es (Pivot.drop q.1.1 xs)).length ≤ (Es q.1.1).length :=
    length_encList_sublist E List.filter_sublist
  have weights : (Es (LeafCredit.lowerWeight q.1.2 u (discount q.1.2 u lo hi))).length ≤ (Es q.1.2).length :=
    LeafCredit.lower_weight_length q.1.2 u (discount q.1.2 u lo hi)
  have budget : (N (q.2-payment q.1.2 u lo hi)).length ≤ (N q.2).length :=
    length_encNat_mono (Nat.sub_le q.2 (payment q.1.2 u lo hi))
  simp only [contract,length_encPair]
  omega

theorem step_length (s : Option WeightedQuery) : (OW (step s)).length ≤ (OW s).length := by
  cases s with
  | none => exact Nat.le_refl _
  | some q =>
    cases found : discover q with
    | none => simp [step,found]
    | some o =>
      by_cases enough : payment q.1.2 o.1.1 o.2.1 o.2.2 ≤ q.2
      · simpa only [step,found,Option.bind_some,Option.elim_some,commit,enough,ite_true,
          encOption_some,List.length_cons,Nat.add_le_add_iff_right] using
          contract_length q o.1.2 o.1.1 o.2.1 o.2.2
      · simp [step,found,commit,enough,encOption_none,encOption_some]

theorem reduce_poly : ComputableInPolyTime reduce W OW := by
  let count := (length_list E).comp (fst (encPair Es Es) N).fst'
  let initial := optionSome W
  exact (iterate_spec count initial step_poly (fun q _ s => (OW s).length ≤ (OW (some q)).length)
    (fun _ => Nat.le_refl _) (fun _ _ s _ h => (step_length s).trans h)
    initial.polyBounded_length (fun _ _ _ _ h => h)).1

attribute [local irreducible] reduce LeafCredit.solve

theorem solve_poly : ComputableInPolyTime solve W OB :=
  optionElimWithInput (body := fun (_ : WeightedQuery) (rest : WeightedQuery) => LeafCredit.solve rest)
    reduce_poly (const (some false)) (LeafCredit.solve_poly.comp (snd W W))

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => LeafCredit.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases new : solve q with
  | none => exact LeafCredit.portfolio_exact (by simpa [portfolio,new] using h)
  | some v =>
    have eq : v = b := by simpa [portfolio,new] using h
    exact eq ▸ solve_exact new

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (old : LeafCredit.portfolio k cap width q = some b) : portfolio k cap width q = some b := by
  cases new : solve q with
  | none => simpa [portfolio,new] using old
  | some v =>
    have eq := Bool.eq_iff_iff.mpr ((solve_exact new).trans (LeafCredit.portfolio_exact old).symm)
    simp [portfolio,new,eq]

attribute [local irreducible] solve LeafCredit.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W OB := by
  have combined := optionElimWithInput (body := fun (_ : WeightedQuery) v => some v) solve_poly
    (LeafCredit.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact combined.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit
