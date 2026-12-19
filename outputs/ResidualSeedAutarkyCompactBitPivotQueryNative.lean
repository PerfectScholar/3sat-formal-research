import ResidualSeedAutarkyCompactBitPivotQuery
import ResidualSeedAutarkyCompactBitPivotRegionsNative

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions_poly -> sourceRegions_poly, regions -> sourceRegions
open Paired.RegionalProjection

set_option maxRecDepth 16500
set_option maxHeartbeats 5400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Regs := encList Ns
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev P := encPair C C
private abbrev Z := encPair Ns encRegionalPlan
private abbrev Zs := encList Z
private abbrev V := encPair C Zs
private abbrev Vs := encList V

private theorem loneZone_poly : ComputableInPolyTime loneZone Regs (encOption Ns) := by
  let empty : ComputableInPolyTime List.isEmpty Regs encBool := listIsEmpty' Ns
  let one := bool_and' (bool_not.comp empty) (empty.comp (listTail Ns))
  let result := (optionSome Ns).comp (headD (encA := Ns) (encL := Regs) [])
  refine (one.ite result (const none)).of_enc_eq ?_
  intro regions
  cases regions with
  | nil => rfl
  | cons head tail => cases tail <;> rfl

private theorem joinBase_poly : ComputableInPolyTime (fun p : CNF Nat × List (CNF Nat) => joinBase p.1 p.2)
    (encPair C Cs) Vs := by
  let input := encPair C Cs
  have each := (listAppend' (fst input C).fst' (snd input C)).prod
    (const (encOut := Zs) [])
  exact mapWithInput (f := fun p s => (p.1 ++ s,[])) (snd C Cs) each

theorem direct_poly : ComputableInPolyTime direct P (encOption Vs) := by
  let input := encPair P Ns
  let current := fst P Ns
  let body := TwoTerminal.localRows_poly.comp (current.snd'.prod (snd P Ns))
  have phases := plan_poly.comp body
  have continuation := joinBase_poly.comp ((fst input Cs).fst'.fst'.prod (snd input Cs))
  have use := optionMapWithInput (f := fun (p : Parts × Names) bs => joinBase p.1.1 bs) phases continuation
  have pick := loneZone_poly.comp (sourceRegions_poly.comp (snd C C))
  refine (optionElimWithInput (body := fun (p : Parts) b => (localPlan p b).map (joinBase p.1))
    pick (const none) use).of_enc_eq ?_
  intro p
  cases chosen : loneZone (sourceRegions p.2) <;> simp [direct,chosen]

theorem queryViews_poly : ComputableInPolyTime queryViews P Vs := by
  refine (optionElimWithInput (body := fun (_ : Parts) qs => qs) direct_poly views_poly
    (snd P Vs)).of_enc_eq ?_
  intro p
  cases chosen : direct p <;> simp [queryViews,chosen]

#print axioms direct_poly
#print axioms queryViews_poly

end CanonicalResidual.SeedAutarky.Compact.BitPivot
