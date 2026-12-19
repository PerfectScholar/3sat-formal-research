import ResidualAffineCoverGuardRankFourDirectSound
import ResidualAffineCoverGuardResynthesizeNative

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open Linear (query pattern Nonzero)
open DistinctSupports (support_mem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (make_poly shift shift_poly shift_good encode encode_sat Sat Avoids)

set_option maxRecDepth 13000
set_option maxHeartbeats 950000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev Q := encPair G (encList G)
private abbrev P := encPair R R
private abbrev I := encPair P N
private abbrev Ns := encList N

private theorem readsName :
    ComputableInPolyTime (fun p : (Clause Nat × Nat) × Literal Nat => p.2.1 == p.1.2)
      (encPair (encPair R N) L) B :=
  beq (snd (encPair R N) L).fst' (fst (encPair R N) L).snd'

theorem touch_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => touch p.1 p.2) (encPair R N) B :=
  anyWithInput (test := fun (p : Clause Nat × Nat) (l : Literal Nat) => l.1 == p.2) (fst R N) readsName

private theorem pattern_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => pattern p.1 p.2) (encPair R N) B := by
  let hit := findWithInput (test := fun (p : Clause Nat × Nat) (l : Literal Nat) => l.1 == p.2) (fst R N) readsName
  let bit := bool_not.comp (snd (encPair R N) L).snd'
  let pick := optionElimWithInput (body := fun (_ : Clause Nat × Nat) (l : Literal Nat) => !l.2) hit (const true) bit
  exact pick.of_enc_eq (fun p => by
    unfold pattern
    cases h : p.1.find? (fun l => l.1 == p.2) <;> rfl)

theorem fill_poly : ComputableInPolyTime (fun p : ParentPair × Nat => fill p.1 p.2) I B := by
  let name := snd P N
  let pair := fst P N
  let left := pair.fst'.prod name
  let right := pair.snd'.prod name
  let belongs := touch_poly.comp left
  let neg := pattern_poly.comp left
  let pos := bool_not.comp (pattern_poly.comp right)
  exact belongs.ite neg pos

private theorem fill_swapped_poly :
    ComputableInPolyTime (fun p : ParentPair × Nat => fill (p.1.2,p.1.1) p.2) I B :=
  fill_poly.comp (((fst P N).snd'.prod (fst P N).fst').prod (snd P N))

theorem pivot_poly : ComputableInPolyTime pivot P (encOption N) := by
  let match_ := beq fill_poly fill_swapped_poly
  exact findWithInput (test := fun p v => fill p v != fill (p.2,p.1) v)
    mentions_poly (bool_not.comp match_)

private theorem equation_poly :
    ComputableInPolyTime (fun p : (ParentPair × Nat) × Nat =>
      interpolateRow p.1.2 p.2 (fill p.1.1 p.1.2) (fill p.1.1 p.2) (fill (p.1.1.2,p.1.1.1) p.2))
      (encPair I N) E := by
  let input := fst I N
  let p := input.snd'
  let v := snd I N
  let where_ := input.fst'.prod v
  let first := fill_poly.comp where_
  let second := fill_swapped_poly.comp where_
  let anchor := fill_poly.comp input
  let pins := encAffineEquation_mk_polyTime N (cons' (const 0) (cons' v (const []))) first
  let parity := bool_xor.comp (anchor.prod first)
  let lines := encAffineEquation_mk_polyTime N (cons' p (cons' v (const []))) parity
  exact ((beq first second).ite pins lines).of_enc_eq (fun p => by
    by_cases eq : fill p.1.1 p.2 = fill (p.1.1.2,p.1.1.1) p.2 <;>
      simp [interpolateRow,eq,Bool.add_eq_xor])

theorem interpolate_poly :
    ComputableInPolyTime (fun p : ParentPair × Nat =>
      interpolate (mentions p.1) p.2 (fill p.1) (fill (p.1.2,p.1.1))) I G := by
  let name := snd I N
  let center := (fst I N).snd'
  let away := bool_not.comp (beq name center)
  let scope := filterWithInput (test := fun (p : ParentPair × Nat) v => v != p.2)
    (mentions_poly.comp (fst P N)) away
  exact mapWithInput scope equation_poly

attribute [local irreducible] mentions pivot interpolate in
theorem pairFour_poly : ComputableInPolyTime pairFour P (encOption G) := by
  let width := (length_list N).comp mentions_poly
  let five := beq width (const (encOut := encUnary) 5)
  let result := optionMapWithInput
    (f := fun p v => interpolate (mentions p) v (fill p) (fill (p.2,p.1))) pivot_poly interpolate_poly
  exact five.ite result (const none)

theorem findFour_poly : ComputableInPolyTime findFour C (encOption G) :=
  findSome_poly (offer := fun (_ : CNF Nat) p => pairFour p)
    (cross_poly R) (pairFour_poly.comp (snd C P))

private theorem query_poly : ComputableInPolyTime query C Q := (const []).prod (map make_poly)

theorem addFour_poly : ComputableInPolyTime addFour C Q := by
  let q := query_poly.comp (fst C G)
  let pending := cons' (snd C G) q.snd'
  exact optionElimWithInput (body := fun (f : CNF Nat) g => ((query f).1,g :: (query f).2))
    findFour_poly query_poly (q.fst'.prod pending)

def addFourCNF (f : CNF Nat) : Query :=
  if EUThreeSAT.syntaxCheck f then addFour (shift f) else query (shift f)

theorem addFourCNF_poly : ComputableInPolyTime addFourCNF C Q :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite (addFour_poly.comp shift_poly) (query_poly.comp shift_poly)

theorem addFourCNF_sat {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    AffineCoverLeaf.SAT (addFourCNF f) ↔ f.Satisfiable := by
  have good := shift_good shape
  have nonzero : Nonzero (shift f) := by
    intro c hc zero
    obtain ⟨l,used,eq⟩ := support_mem.mp zero
    have test := List.all_eq_true.mp (good.2 c hc) l used
    simp [eq] at test
  have legal := (EUThreeSAT.syntaxCheck_iff _).mpr shape
  have step : AffineCoverLeaf.SAT (addFourCNF f) ↔ AffineCoverLeaf.SAT (query (shift f)) := by
    rw [addFourCNF,ite_eq_left legal]
    exact exists_congr fun a => addFour_exact good.1 nonzero a
  have same : AffineCoverLeaf.SAT (query (shift f)) ↔
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat
        (CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode f) := by
    simp [query,AffineCoverLeaf.SAT,AffineSystem.Holds,
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
      CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
  exact step.trans (same.trans (encode_sat shape))

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
