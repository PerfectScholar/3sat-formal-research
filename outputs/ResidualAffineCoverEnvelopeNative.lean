import ResidualAffineCoverEnvelopeSolve
import ResidualAffinePhaseMaskGramHullNative
import ResidualAffineCoverLeafNative

namespace CanonicalResidual.PhaseJoin.AffineCoverEnvelope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (encTable implies_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (hull_poly)

set_option maxRecDepth 12000
set_option maxHeartbeats 6200000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev V := encPair G G
private abbrev P := encPair Q G
private abbrev T := encPair Q V
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B

theorem regions_poly : ComputableInPolyTime regions Q encTable := by
  let base := (fst Q G).fst'
  let d := snd Q G
  let entry := (listAppend' d base).prod (const (encOut := encIntBin) (1 : Int))
  exact mapWithInput (f := fun (q : Query) d => (d ++ q.1,1)) (snd G D) entry

theorem envelope_poly : ComputableInPolyTime envelope Q G :=
  optionGetDWithInput (hull_poly.comp regions_poly) (const AffineCoverLeaf.bottom)

attribute [local irreducible] AffineRelativeBasis.select blockNeg in
theorem blockNeg_poly :
    ComputableInPolyTime (fun p : Equations × Equations => blockNeg p.1 p.2) V G := by
  let rows := AffineRelativeBasis.select_poly
  let empty := (listIsEmpty' encEqn).comp rows
  let tiny := unary_le' ((length_list encEqn).comp rows) (const 1)
  let first := listGetDWithInput rows (const 0) (⟨[],false⟩ : Eqn)
  let neg := cons' (AffineWidthTwo.negate_poly.comp first) (const [])
  apply (empty.ite (const AffineCoverLeaf.bottom) (tiny.ite neg (const []))).of_enc_eq
  intro p
  have agree (ds : Equations) :
      (match ds with
        | [] => AffineCoverLeaf.bottom
        | [e] => [AffineWidthTwo.negate e]
        | _ => []) =
      (if ds.isEmpty then AffineCoverLeaf.bottom
       else if decide (ds.length ≤ 1) then [AffineWidthTwo.negate (ds.getD 0 ⟨[],false⟩)] else []) := by
    cases ds with
    | nil => rfl
    | cons e tail =>
      cases tail with
      | nil => rfl
      | cons late rest => simp
  rw [blockNeg]
  exact congrArg (fun x : Equations => G x) (agree (AffineRelativeBasis.select p.1 p.2))

theorem interior_poly :
    ComputableInPolyTime (fun p : Query × Equations => interior p.1 p.2) P G := by
  let h := snd Q G
  let data := fst P G
  let block := blockNeg_poly.comp (data.snd'.prod (snd P G))
  let tail := flatMapWithInput (f := fun (p : Query × Equations) d => blockNeg p.2 d)
    (fst Q G).snd' block
  exact listAppend' h tail

theorem candidate_poly : ComputableInPolyTime candidate Q V :=
  ((snd Q G).prod interior_poly).comp (id'.prod envelope_poly)

theorem crossing_poly :
    ComputableInPolyTime (fun p : Query × Equations => crossing p.1 p.2) P B := by
  let trial := listAppend' (snd P G) (fst P G).snd'
  exact anyWithInput (test := fun (p : Query × Equations) d => XORSAT.solve (d ++ p.2))
    (fst Q G).snd' (XORSAT.computableInPolyTime_solve.comp trial)

theorem compress_poly : ComputableInPolyTime compress Q (encOption V) := by
  let b := snd Q V
  let escapes := crossing_poly.comp ((fst Q V).prod b.snd')
  let outcome := escapes.ite (const none) ((optionSome V).comp b)
  exact outcome.comp (id'.prod candidate_poly)

theorem budget_poly : ComputableInPolyTime budget V U :=
  unary_add' ((length_list encEqn).comp (fst G G)) ((length_list encEqn).comp (snd G G))

theorem volume_poly :
    ComputableInPolyTime (fun p : Equations × Band => volume p.1 p.2) (encPair G V) N := by
  let band := snd G V
  let size := budget_poly.comp band
  let q := fst G V
  let outer := AffineCoverLeaf.mass_poly.comp (size.prod (q.prod band.fst'))
  let inner := AffineCoverLeaf.mass_poly.comp (size.prod (q.prod band.snd'))
  exact binary_sub' outer inner

theorem solveBand_poly : ComputableInPolyTime solveBand (encPair G V) B := by
  let b := snd G V
  let encloses := implies_poly.comp ((fst G V).prod b.fst')
  exact bool_or' (bool_not.comp encloses) (XORSAT.computableInPolyTime_solve.comp b.snd')

theorem run_poly : ComputableInPolyTime run Q O := by
  let fallback := AffineCoverLeaf.run_poly
  let decide_ := solveBand_poly.comp ((fst Q V).fst'.prod (snd Q V))
  exact optionElimWithInput (body := fun (q : Query) (b : Band) => some (solveBand (q.1,b)))
    compress_poly fallback ((optionSome B).comp decide_)

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF O := by
  let compiled := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_poly
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (run_poly.comp ((const []).prod compiled)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverEnvelope

