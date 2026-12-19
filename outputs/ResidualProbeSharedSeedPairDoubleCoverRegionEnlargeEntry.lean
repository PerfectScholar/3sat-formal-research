import ResidualProbeSharedSeedPairDoubleCoverRegionEnlargeNative
import ResidualProbeSharedSeedPairDoubleCoverRegionMaximal

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem enlarged_plan_spec {g : Edges} {r : RegionPlan} (found : enlargedPlan g = some r) :
    Region g r.2 r.1 ∧ SurplusAtLeast g r.1 ∧ Tie.pick (Pivot.drop g r.2.2.2) = none ∧
      ¬∃ c, Region g c r.1 ∧ r.2.2.1.toFinset ⊆ c.2.1.toFinset ∧ (c.2.1.toFinset \ r.2.2.1.toFinset).Nonempty := by
  cases initial : plan g with
  | none =>
    have stays : fillStep g none = none := rfl
    simp [enlargedPlan,fillRun,fillStart,initial,Function.iterate_fixed stays] at found
  | some p =>
    obtain ⟨r',actual,margin,ok,_,_,_,fixed⟩ := enlarged_plan_correct initial
    obtain rfl := Option.some.inj (actual.symm.trans found)
    have bound : SurplusAtLeast g r'.1 := margin.symm ▸ (plan_correct initial).2.2.1
    exact ⟨ok,bound,fixed,(fixed_head_iff_maximal_side ok bound).mp fixed⟩

def prepareEnlarged (q : Tie.FixedPoint.Query) : Option (Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query) :=
  (enlargedPlan q.1).map fun p => children q p.2

theorem prepared_enlarged_exact {q : Tie.FixedPoint.Query}
    {p : Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query}
    (found : prepareEnlarged q = some p) : Tie.FixedPoint.within q ↔
      (∃ r, p.1 = some r ∧ Tie.FixedPoint.within r) ∨ (∃ r, p.2 = some r ∧ Tie.FixedPoint.within r) := by
  obtain ⟨r,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨shape,margin,_,_⟩ := enlarged_plan_spec selected
  change Tie.FixedPoint.within (q.1,q.2) ↔ _
  rw [split_region_exact shape margin]
  exact or_congr (surviving_exact q r.2.2.1).symm (surviving_exact q r.2.2.2).symm

private abbrev N := encNat
private abbrev Es := encList (encPair N N)
private abbrev Ns := encList N
private abbrev Z := encPair N (encPair Ns Ns)
private abbrev R := encPair N Z
private abbrev Q := encPair Es N
private abbrev O := encOption Q

theorem prepare_enlarged_poly : ComputableInPolyTime prepareEnlarged Q (encOption (encPair O O)) := by
  let q := fst Q R
  let b := (snd Q R).snd'
  let side := surviving_poly.comp (q.prod b.snd'.fst')
  let head := surviving_poly.comp (q.prod b.snd'.snd')
  have build : ComputableInPolyTime (fun p : Tie.FixedPoint.Query × RegionPlan => children p.1 p.2.2)
      (encPair Q R) (encPair O O) := (side.prod head).of_enc_eq (fun _ => rfl)
  exact optionMapWithInput (f := fun (q : Tie.FixedPoint.Query) (p : RegionPlan) => children q p.2)
    (enlarged_plan_poly.comp (fst Es N)) build

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
