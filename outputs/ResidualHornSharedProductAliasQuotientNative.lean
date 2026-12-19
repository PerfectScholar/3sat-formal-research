import ResidualHornSharedProductAliasQuotient

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn)
open SharedJoinHardness (Frames encFrames)
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone (Datum Table rewrite_poly)

set_option maxHeartbeats 2450000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev F := encFrames
private abbrev L := encPair N B
private abbrev S := encPair G K
private abbrev Q := encPair S N
private abbrev D := encPair O L
private abbrev T := encList (encPair N D)

private theorem relates_poly :
    ComputableInPolyTime (fun p : Equations × (Nat × Literal Nat) => relates p.1 p.2.1 p.2.2)
      (encPair G (encPair N L)) B := by
  let x := (snd G (encPair N L)).fst'
  let r := (snd G (encPair N L)).snd'
  let xs := cons' x (cons' r.fst' (const []))
  let law := encAffineEquation_mk_polyTime N xs (bool_not.comp r.snd')
  exact AffineWidthTwo.implies_poly.comp ((fst G (encPair N L)).prod law)

private theorem class_poly :
    ComputableInPolyTime (fun p : Equations × (Nat × Nat) => sameClass p.1 p.2.1 p.2.2)
      (encPair G (encPair N N)) B := by
  let src := fst G (encPair N N)
  let pair := snd G (encPair N N)
  let way (b : Bool) := relates_poly.comp (src.prod (pair.fst'.prod (pair.snd'.prod (const b))))
  exact bool_or' (way true) (way false)

private theorem first_poly : ComputableInPolyTime firstOf Q (encOption N) := by
  let ctx := fst Q N
  let y := snd Q N
  have test := class_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod y))
  exact findWithInput (test := fun (q : Scope × Nat) y => sameClass q.1.1 q.2 y) (fst S N).snd' test

private theorem representative_poly : ComputableInPolyTime representative Q L := by
  let ctx := fst Q N
  let y := snd Q N
  have sign := relates_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod (y.prod (const true))))
  have selected := optionMapWithInput (f := fun (q : Scope × Nat) y => (y,relates q.1.1 q.2 (y,true)))
    first_poly (y.prod sign)
  exact optionGetDWithInput selected ((snd S N).prod (const true))

private theorem constant_poly :
    ComputableInPolyTime (fun p : Equations × Nat => constant p.1 p.2) (encPair G N) O := by
  let law (b : Bool) := AffineClauseLearning.pin_poly.comp ((snd G N).prod (const b))
  let test (b : Bool) := AffineWidthTwo.implies_poly.comp ((fst G N).prod (law b))
  exact (test true).ite (const (some true)) ((test false).ite (const (some false)) (const none))

private theorem choose_poly : ComputableInPolyTime choose Q D := by
  let test := constant_poly.comp ((fst S N).fst'.prod (snd S N))
  let fallback := (const (encOut := O) none).prod representative_poly
  let data := fst Q B
  let yes := (optionSome B).comp (snd Q B)
  let keep := data.snd'.prod (const (encOut := B) true)
  exact (optionElimWithInput (body := fun (q : Scope × Nat) b => (some b,(q.2,true))) test fallback
    (yes.prod keep)).of_enc_eq (fun q => by cases h : constant q.1.1 q.2 <;> simp [choose,h])

theorem table_poly : ComputableInPolyTime table S T :=
  mapWithInput (f := fun (q : Scope) x => (x,choose (q,x))) (snd G K) ((snd S N).prod choose_poly)

theorem hidden_poly : ComputableInPolyTime hidden S K := by
  let d := choose_poly
  let merged := bool_not.comp (beq d.snd'.fst' (snd S N))
  let changed := bool_or' (optionIsSome d.fst') merged
  exact filterWithInput (test := fun (q : Scope) x => unnecessary (q,x)) (snd G K) changed

private theorem scope_poly : ComputableInPolyTime scope G S := id'.prod AffineRows.labels_poly

theorem affine_quotient_poly : ComputableInPolyTime affineQuotient G G :=
  AffineRows.project_poly.comp (id'.prod (hidden_poly.comp scope_poly))

theorem compact_poly : ComputableInPolyTime compact F F := by
  let rows := snd C G
  let contents := table_poly.comp (scope_poly.comp rows)
  exact (rewrite_poly.comp (contents.prod (fst C G))).prod (affine_quotient_poly.comp rows)

private theorem transfer_poly : ComputableInPolyTime transfer F F := by
  let prep := AffineFrameFeedback.enrich_poly.comp ((snd C G).prod (fst C G))
  exact (fst C G).prod prep.fst'

theorem quotient_poly : ComputableInPolyTime quotient F F :=
  ((XORSAT.computableInPolyTime_solve.comp (snd C G)).ite compact_poly (const ([[]],[]))).comp transfer_poly

theorem solve_poly : ComputableInPolyTime solve F O :=
  (optionElimWithInput (body := fun (_ : Frames) b => some b) (Frontier.solve_poly.comp quotient_poly)
    Frontier.solve_poly ((optionSome B).comp (snd F B))).of_enc_eq
    (fun p => by cases h : Frontier.solve (quotient p) <;> simp [solve,h])

theorem normal_poly : ComputableInPolyTime normal F F := Frontier.reduce_poly.comp quotient_poly

theorem P_eq_NP_of_separated_core_solver (d : Frames → Bool) (time : ComputableInPolyTime d F B)
    (exactCore : ∀ p,Thin p.1 → Frontier.step p = p → Separated p.2 → (d p = true ↔ SharedJoinHardness.Joint p))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply SharedJoinHardness.P_eq_NP_of_compiled_frame_solver (d ∘ normal) (time.comp normal_poly) _ enc
  intro f _
  let p := SharedJoinHardness.summarize (SharedJoinHardness.encode f)
  have thin : Thin p.1 := SharedBinary.frame_binary 1 _
  have coreThin := (Frontier.iterate_exact (quotient_thin thin) (Frontier.size (quotient p))).1
  have ready := normal_ready p
  exact (exactCore (normal p) coreThin ready.1 ready.2).trans (normal_exact thin)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient
