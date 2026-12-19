import ResidualSeedAutarkyCompactFactoredViews
import ResidualSeedAutarkyCompactFrozenRailsNative
import ResidualSeedAutarkyCompactBitPivotQueryNative
import ResidualAffineBoundarySyndromeNative

namespace CanonicalResidual.SeedAutarky.Compact.FactoredViews

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open ConditionalHornPairs.Regional (partition_poly)
open Paired.RegionalProjection (buildBank_poly live live_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts parts_poly)

set_option maxRecDepth 20000
set_option maxHeartbeats 6200000
attribute [local irreducible] ComputableInPolyTime panel panels owner query build active BitPivot.queryViews

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev Q := GuardImplicationTable.encOracle
private abbrev J := encPair Ns (encList Q)
private abbrev Tb := encPair Q (encList J)
private abbrev Tbs := encList Tb
private abbrev P := encPair Ns Tbs
private abbrev Ps := encList P
abbrev encIndex := encPair Ns Ps

theorem panel_poly : ComputableInPolyTime panel C P := by
  have banks := (map buildBank_poly).comp (BitPivot.queryViews_poly.comp partition_poly)
  unfold panel
  exact (CNF.computableInPolyTime_distinctVars N).prod banks

theorem panels_poly : ComputableInPolyTime panels C Ps := by
  unfold panels
  exact (map panel_poly).comp parts_poly

private theorem owner_poly : ComputableInPolyTime (fun p : List Panel × Nat => owner p.1 p.2)
    (encPair Ps N) (encOption P) := by
  let input := encPair Ps N
  let j := snd input P
  let name := (fst input P).snd'
  unfold owner
  exact findWithInput (test := fun (p : List Panel × Nat) j => j.1.contains p.2)
    (fst Ps N) (contains j.fst' name)

theorem query_poly : ComputableInPolyTime (fun p : List Panel × Nat => query p.1 p.2) (encPair Ps N) B := by
  let input := encPair Ps N
  let j := snd input P
  let layout := encPair input P
  let v := (fst input P).snd'
  let eval := live_poly.comp ((snd layout Tb).prod (v.comp (fst layout Tb)))
  have inspect := anyWithInput (test := fun (p : (List Panel × Nat) × Panel) t => live t p.1.2) j.snd' eval
  refine (optionElimWithInput (body := fun (p : List Panel × Nat) j => j.2.any fun t => live t p.2)
    owner_poly (const true) inspect).of_enc_eq ?_
  intro p
  cases h : owner p.1 p.2 <;> simp [query,h]

theorem build_poly : ComputableInPolyTime build C encIndex := by
  let args := ((id' (encIn := C)).prod FrozenRails.frozen_poly)
  let conditioned := panels_poly.comp FrozenRails.payloadWith_poly
  unfold build
  exact ((snd C Ns).prod conditioned).comp args

theorem active_poly : ComputableInPolyTime (fun p : Index × Nat => active p.1 p.2) (encPair encIndex N) B := by
  let index := fst encIndex N
  let name := snd encIndex N
  let pinned := contains index.fst' name
  unfold active
  exact pinned.ite (const false) (query_poly.comp (index.snd'.prod name))

theorem direct_table_count (f : CNF Nat) (n : Nat)
    (directBound : ∀ g ∈ parts f,∃ qs,BitPivot.direct (ConditionalHornPairs.Regional.partition g) = some qs ∧
      qs.length ≤ n) :
    ((panels f).map fun p => p.2.length).sum ≤ n * (parts f).length := by
  have each (g : CNF Nat) (hg : g ∈ parts f) : (panel g).2.length ≤ n := by
    obtain ⟨qs,selected,count⟩ := directBound g hg
    simpa [panel,BitPivot.queryViews,selected] using count
  have total := List.sum_le_sum (f := fun g => (panel g).2.length) (g := fun _ => n) each
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ n] at total
  simpa only [panels,List.map_map,Function.comp_def] using total

#print axioms direct_table_count
#print axioms panel_poly
#print axioms panels_poly
#print axioms query_poly
#print axioms build_poly
#print axioms active_poly

end CanonicalResidual.SeedAutarky.Compact.FactoredViews
