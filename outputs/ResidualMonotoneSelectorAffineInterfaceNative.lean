import ResidualMonotoneSelectorAffineInterfaceSolve
import ResidualMonotoneSelectorBoundaryNative
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev A := XORSAT.encoding
private abbrev AN := AffineDenialFusion.encQuery
private abbrev P := encPair N N
private abbrev KS := encList P
private abbrev PS := encList KS
private abbrev Post := encPair P R
private abbrev Posts := encList Post
private abbrev PlanEnc := encPair C (encPair Posts PS)
private abbrev K := encPair P (encPair L (encPair L L))
private abbrev GS := encList (encPair P K)
private abbrev E := encPair (encList V) GS
private abbrev Q := encPair E R

theorem trim_bits_bound (c : Closed) (kept : Names) :
    (A (trim c kept).1).length ≤ c.1.length * (4 * (V (visibleLabels c.1 kept)).length + 5) :=
  (AffineRows.board_size (trim_board c kept)).trans
    (Nat.mul_le_mul_right _ (trim_rows_bound c kept))

theorem hiddenLabels_poly : ComputableInPolyTime (fun q : Equations × Names =>
    hiddenLabels q.1 q.2) (encPair A V) V := by
  let I := encPair A V
  let catalogue := AffineRows.labels_poly.comp (fst A V)
  let test := bool_not.comp (contains (fst I N).snd' (snd I N))
  exact filterWithInput (test := fun (q : Equations × Names) (n : Nat) => !q.2.contains n) catalogue test

theorem trim_poly : ComputableInPolyTime (fun q : Closed × Names => trim q.1 q.2)
    (encPair AN V) AN := by
  let c := fst AN V
  let hidden := hiddenLabels_poly.comp (c.fst'.prod (snd AN V))
  exact (AffineRows.project_poly.comp (c.fst'.prod hidden)).prod c.snd'

theorem visible_poly : ComputableInPolyTime (fun q : Plan × Closed => visible q.1 q.2)
    (encPair PlanEnc AN) V := by
  let clauseVars := (CNF.computableInPolyTime_vars N).comp (snd PlanEnc AN).snd'
  exact listAppend' clauseVars (deltaSeeds_poly.comp (fst PlanEnc AN))

attribute [local irreducible] trim visible observe in
theorem observe_poly : ComputableInPolyTime (fun q : Plan × Closed => observe q.1 q.2)
    (encPair PlanEnc AN) AN := by
  let program := trim_poly.comp ((snd PlanEnc AN).prod visible_poly)
  exact program.of_enc_eq (fun q => by rw [observe]; rfl)

attribute [local irreducible] solveClosed observe splitCore Boundary.solveSplit in
theorem solveClosed_poly : ComputableInPolyTime (fun q : Plan × Closed => solveClosed q.1 q.2)
    (encPair PlanEnc AN) O := by
  let data := fst PlanEnc AN
  let pieces := splitCore_poly.comp (data.prod observe_poly)
  let program := solveSplitPrepared_poly.comp (data.prod pieces)
  exact program.of_enc_eq (fun q => by rw [solveClosed]; rfl)

attribute [local irreducible] solvePlan solveClosed closeCore in
theorem solvePlan_poly : ComputableInPolyTime solvePlan PlanEnc O := by
  let branch := (snd C (encPair Posts PS)).snd'
  have empty : ComputableInPolyTime (List.isEmpty (α := Keys)) PS B := by fun_prop
  let closed := closeCore_poly.comp (fst C (encPair Posts PS))
  let ask := solveClosed_poly.comp ((id' (encIn := PlanEnc)).prod closed)
  let program := (empty.comp branch).ite (const (some false)) ask
  exact program.of_enc_eq (fun q => by rw [solvePlan]; rfl)

attribute [local irreducible] run solvePlan makePlan in
theorem run_poly : ComputableInPolyTime run Q O := by
  let program := (valid_poly.comp (fst E R)).ite (solvePlan_poly.comp makePlan_poly) (const none)
  exact program.of_enc_eq (fun q => by rw [run]; rfl)

def runCNF (q : CNF Nat × Pins) : Option Bool := (fromCNF q.1).bind fun inst => run (inst,q.2)

theorem runCNF_exact {q : CNF Nat × Pins} {b : Bool} (hit : runCNF q = some b) :
    b = true ↔ (q.1 ++ unitRows q.2 : CNF Nat).Satisfiable := by
  unfold runCNF at hit
  cases found : fromCNF q.1 with
  | none => simp [found] at hit
  | some inst =>
    rw [found,Option.bind_some] at hit
    exact (run_exact hit).trans (exists_congr (fromCNF_exact found q.2)).symm

theorem runCNF_poly : ComputableInPolyTime runCNF (encPair C R) O := by
  let I := encPair C R
  let prep := fromCNF_poly.comp (fst C R)
  let query := (snd I E).prod (fst I E).snd'
  let ask := run_poly.comp query
  apply (optionElimWithInput (body := fun (q : CNF Nat × Pins) (inst : Instance) => run (inst,q.2))
    prep (const none) ask).of_enc_eq
  intro q
  simp only [runCNF,Function.comp_apply]
  cases fromCNF q.1 <;> rfl

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface
