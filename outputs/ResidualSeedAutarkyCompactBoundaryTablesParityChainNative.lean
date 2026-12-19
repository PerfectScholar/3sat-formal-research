import ResidualSeedAutarkyCompactBoundaryTablesParityChain
import ResidualSeedAutarkyCompactBoundaryTablesAffineNative
import ResidualProbeSharedSeedPairCoverEliminateAffineWiresNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin
open AffineSharedElimination.Update (encStage)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev E := encAffineEquation N
private abbrev T := encPair Ns (encPair Ns (encList (encPair Ns (encPair B Ns))))
private abbrev Ts := encList T
private abbrev F := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList F
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Out := encOption B

set_option maxRecDepth 23000
set_option maxHeartbeats 4700000
attribute [local irreducible] ComputableInPolyTime table Polarity.build Gauge.finish
attribute [local irreducible] CoverEliminate.Polarity.compress CoverEliminate.Stabilizer.reduce
attribute [local irreducible] AffineSharedElimination.Update.accepts CoverEliminate.AffineFrame.prepareFrame
attribute [local irreducible] Affine.decideLive AffineRows.project

private theorem renamed_poly : ComputableInPolyTime renamed C C := by
  let v := CoverEliminate.AffineWires.visible_poly.comp (fst N B)
  exact map (map (v.prod (snd N B)))

private theorem eqFactor_poly : ComputableInPolyTime eqFactor E F := by
  let e := fst E Ns
  let args := encPair E Ns
  let scope := (AutarkyProfile.dedup_poly N).comp (encAffineEquation_vars_polyTime N (id' (encIn := E)))
  let config := fst args N
  let mask := mapToBitsWithInput (f := fun (p : AffineEquation Nat × List Nat) v => p.2.contains v)
    (encAffineEquation_vars_polyTime N e) (contains config.snd' (snd args N))
  let sum := XORSAT.computableInPolyTime_sum.comp mask
  let equals := beq sum (encAffineEquation_rhs_polyTime N e)
  exact CoverEliminate.tableOf_poly 3 scope (equals.ite (const 0) (const 1))

theorem packed_poly : ComputableInPolyTime packed S Net :=
  listAppend'
    ((map eqFactor_poly).comp (CoverEliminate.AffineWires.encode_poly.comp (fst G C)))
    (Closure.pack_poly.comp (renamed_poly.comp (snd G C)))

private theorem orderRow_poly : ComputableInPolyTime orderRow E E := by
  let args := encPair Ns N
  let sorted := insertionSortWithInput (r := fun (_ : List Nat) a b => a ≤ b) (id' (encIn := Ns))
    (binary_le' (fst args N).snd' (snd args N))
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  exact encAffineEquation_mk_polyTime N (sorted.comp vars)
    (encAffineEquation_rhs_polyTime N (id' (encIn := E)))

private theorem projected_poly : ComputableInPolyTime projected S S := by
  let hidden := AffineAbsorption.hidden_poly.comp ((id' (encIn := S)).prod (const (encOut := Ns) []))
  let eqs := AffineRows.project_poly.comp ((fst G C).prod hidden)
  exact ((map orderRow_poly).comp eqs).prod (snd G C)

theorem solveMixed_poly : ComputableInPolyTime solveMixed S Out := by
  let check := (computableInPolyTime_all_length_le 3).comp (snd G C)
  unfold solveMixed
  exact check.ite (Gauge.finish_poly.comp (packed_poly.comp projected_poly)) (const none)

theorem decideLive_poly : ComputableInPolyTime decideLive S Out := by
  let cases_ := optionElimWithInput (body := fun (_ : AffineAbsorption.State) b => some b)
    Affine.decideLive_poly solveMixed_poly ((optionSome B).comp (snd S B))
  exact cases_.of_enc_eq (fun p => by unfold decideLive; cases Affine.decideLive p <;> rfl)

theorem solve_poly : ComputableInPolyTime solve Net Out := by
  let d := encPair (encPair Net G) encStage
  let stage := snd (encPair Net G) encStage
  let raw := (fst (encPair Net G) encStage).fst'
  let eqs := (fst (encPair Net G) encStage).snd'
  let check := AffineSharedElimination.Update.accepts_poly.comp (stage.prod (const (encOut := G) []))
  let left := CoverEliminate.Clauses.decode_poly.comp (CoverEliminate.AffineFrame.withTape_poly.comp (stage.prod raw))
  let decide := decideLive_poly.comp (eqs.prod left)
  let prepare := (id' (encIn := Net)).prod CoverEliminate.AffineFrame.frame_poly
  let next := (id' (encIn := encPair Net G)).prod (CoverEliminate.AffineFrame.prepareFrame_poly.comp (snd Net G))
  exact ((check.ite decide (const (some false))).comp next).comp prepare

private theorem orElse_poly {left right : CoverEliminate.Network → Option Bool}
    (first : ComputableInPolyTime left Net Out) (next : ComputableInPolyTime right Net Out) :
    ComputableInPolyTime (fun ts => (left ts).orElse fun _ => right ts) Net Out := by
  let use := optionElimWithInput (body := fun (_ : CoverEliminate.Network) b => some b)
    first next ((optionSome B).comp (snd Net B))
  exact use.of_enc_eq (fun ts => by cases left ts <;> rfl)

private theorem afterMerge_poly : ComputableInPolyTime afterMerge Net Out :=
  orElse_poly solve_poly (Closure.finishStable_poly.comp CoverEliminate.Stabilizer.reduce_poly)

theorem afterPolarity_poly : ComputableInPolyTime afterPolarity Net Out :=
  orElse_poly Gauge.finish_poly (afterMerge_poly.comp CoverEliminate.Stabilizer.merged_poly)

private theorem evaluation_poly :
    ComputableInPolyTime (fun p : List Tile × Nat => evaluation p.1 p.2) (encPair Ts N) Out := by
  let root := encPair Ts N
  let args := fst root T
  let item := snd root T
  let pairs := table_poly.comp (args.snd'.prod item)
  let net := mapWithInput (f := fun (p : List Tile × Nat) t => table p.2 t) (fst Ts N) pairs
  exact afterPolarity_poly.comp (CoverEliminate.Polarity.compress_poly.comp net)

theorem probe_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => probe p.1 p.2) (encPair C N) Out := by
  let recipe := encPair C N
  let found := Polarity.build_poly.comp (fst C N)
  let check := evaluation_poly.comp ((snd recipe Ts).prod (fst recipe Ts).snd')
  let out := optionElimWithInput (body := fun (p : CNF Nat × Nat) boxes => evaluation boxes p.2)
    found (const none) check
  refine out.of_enc_eq ?_
  intro p
  unfold probe
  dsimp only [Function.comp_apply]
  cases Polarity.build p.1 <;> rfl

theorem sat_poly : ComputableInPolyTime sat C Out :=
  probe_poly.comp ((id' (encIn := C)).prod BinaryTorsoPath.Cycle.fresh_poly)

#print axioms packed_poly
#print axioms solveMixed_poly
#print axioms decideLive_poly
#print axioms solve_poly
#print axioms afterPolarity_poly
#print axioms probe_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain
