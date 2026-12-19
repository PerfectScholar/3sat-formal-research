import ResidualAffineCoverGuardResynthesizeScan
import ResidualAffinePhaseMaskQuartetNative
import ResidualAffineCoverGuardNative
import ResidualScopeGuardStarLinearEncoding

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open Linear (query)
open DistinctSupports (support_mem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet
  (cross_poly sums_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (same same_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 14000
set_option maxHeartbeats 650000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev P := encPair R R
private abbrev O := encOption G
private abbrev QP := encPair Q P

private theorem mentions_bound (p : ParentPair) : (mentions p).length ≤ 6 := by
  have le := (List.eraseDups_sublist ((p.1.take 3 ++ p.2.take 3).map Prod.fst)).length_le
  simp only [List.length_map,List.length_append,List.length_take] at le
  have a := Nat.min_le_left 3 p.1.length
  have b := Nat.min_le_left 3 p.2.length
  change (mentions p).length ≤ min 3 p.1.length + min 3 p.2.length at le
  omega

theorem mentions_poly : ComputableInPolyTime mentions P Ns := by
  let takeThree : ComputableInPolyTime (fun r : Clause Nat => r.take 3) R R :=
    listTakeWithInput id' (const (encOut := encUnary) 3)
  let joint := listAppend' (takeThree.comp (fst R R)) (takeThree.comp (snd R R))
  let names := (map (fst N B)).comp joint
  let matcher := beq (fst (encPair P N) N).snd' (snd (encPair P N) N)
  exact eraseDupsByWithInput (r := fun (_ : ParentPair) (a b : Nat) => a == b) names matcher

theorem inventory_poly : ComputableInPolyTime inventory P G := by
  let blankPin : ComputableInPolyTime (fun v : Nat => (⟨[0,v],false⟩ : Eqn)) N E :=
    encAffineEquation_mk_polyTime N (cons' (const 0) (cons' id' (const []))) (const false)
  have allPins : ComputableInPolyTime (fun p => pinList (mentions p) (fun _ => false)) P G :=
    (map blankPin).comp mentions_poly
  have basis : ComputableInPolyTime (fun p => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank.sums
      (pinList (mentions p) (fun _ => false))) P G := by
    apply ((sums_poly 6).comp allPins).of_enc_eq
    intro p
    have width : (pinList (mentions p) (fun _ => false)).length ≤ 6 := by
      simpa only [pinList,List.length_map] using mentions_bound p
    simp only [Function.comp_apply,List.take_of_length_le width]
  exact listAppend' basis ((map AffineWidthTwo.negate_poly).comp basis)

theorem trials_poly : ComputableInPolyTime trials P D := by
  let rowPair := encPair E E
  let ctx := (fst (encPair G rowPair) E).snd'
  let three := cons' ctx.fst' (cons' ctx.snd' (cons' (snd (encPair G rowPair) E) (const [])))
  let one := mapWithInput (f := fun (p : Equations × (Eqn × Eqn)) r => [p.2.1,p.2.2,r])
    (fst G rowPair) three
  let all := flatMapWithInput (f := fun (rows : Equations) (p : Eqn × Eqn) =>
      rows.map fun r => [p.1,p.2,r]) (cross_poly E) one
  exact all.comp inventory_poly

attribute [local irreducible] impossible in
theorem certify_poly :
    ComputableInPolyTime (fun p : Query × Equations => certify p.1 p.2) (encPair Q G) B := by
  let q := fst Q G
  let h := snd Q G
  let rankPoly := (length_list E).comp (AffineRelativeBasis.select_poly.comp ((const []).prod h))
  let three := beq rankPoly (const (encOut := encUnary) 3)
  let live := XORSAT.computableInPolyTime_solve.comp h
  let fails : ComputableInPolyTime (fun p : Query × Equations => impossible p.1 p.2) (encPair Q G) B :=
    AffineCoverGuard.impossible_poly
  let t := fst (encPair Q G) G
  let fresh := bool_not.comp (same_poly.comp (t.snd'.prod (snd (encPair Q G) G)))
  let novel := allWithInput (test := fun (p : Query × Equations) d => !same p.2 d) q.snd' fresh
  exact bool_and' (bool_and' (bool_and' three live) fails) novel

attribute [local irreducible] certify trials mentions in
theorem tryPair_poly :
    ComputableInPolyTime (fun p : Query × ParentPair => tryPair p.1 p.2) QP O := by
  let parent := snd Q P
  let width := (length_list N).comp (mentions_poly.comp parent)
  let five := beq width (const (encOut := encUnary) 5)
  let test := certify_poly.comp ((fst QP G).fst'.prod (snd QP G))
  let scan := findWithInput (test := fun (p : Query × ParentPair) h => certify p.1 h)
    (trials_poly.comp parent) test
  exact five.ite scan (const none)

private theorem query_poly : ComputableInPolyTime query C Q :=
  (const []).prod (map CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.make_poly)

attribute [local irreducible] tryPair query in
theorem find_poly : ComputableInPolyTime find C O := by
  let input := encPair Q C
  let step := tryPair_poly.comp ((fst input P).fst'.prod (snd input P))
  let all := findSome_poly (offer := fun (p : Query × CNF Nat) pair => tryPair p.1 pair)
    ((cross_poly R).comp (snd Q C)) step
  exact all.comp (query_poly.prod id')

theorem add_poly : ComputableInPolyTime add C Q := by
  let q := query_poly.comp (fst C G)
  let pending := cons' (snd C G) q.snd'
  exact optionElimWithInput (body := fun (f : CNF Nat) g => ((query f).1,g :: (query f).2))
    find_poly query_poly (q.fst'.prod pending)

def addCNF (f : CNF Nat) : Query :=
  add (CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.shift f)

theorem addCNF_poly : ComputableInPolyTime addCNF C Q :=
  add_poly.comp CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.shift_poly

theorem addCNF_sat {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    AffineCoverLeaf.SAT (addCNF f) ↔ f.Satisfiable := by
  have step : AffineCoverLeaf.SAT (addCNF f) ↔
      AffineCoverLeaf.SAT (query (CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.shift f)) :=
    exists_congr fun a => add_exact _ a
  have base : AffineCoverLeaf.SAT (query (CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.shift f)) ↔
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat
        (CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode f) := by
    simp [query,AffineCoverLeaf.SAT,AffineSystem.Holds,
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
  exact step.trans (base.trans (CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_sat well))

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
