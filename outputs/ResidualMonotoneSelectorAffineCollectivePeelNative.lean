import ResidualMonotoneSelectorAffineCollectivePeelSolve
import ResidualMonotoneSelectorAffineClausePeelNative
import ResidualAffineUnitPropagationNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin

set_option maxRecDepth 8500
set_option maxHeartbeats 2900000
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
private abbrev G := encPair A V
private abbrev U := encPair C N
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

theorem sides_poly : ComputableInPolyTime sides U (encPair C C) := by
  let lo := (AutarkyProfile.dedup_poly R).comp (BoundedPivot.phase_poly false)
  let hi := (AutarkyProfile.dedup_poly R).comp (BoundedPivot.phase_poly true)
  let size := length_list R
  apply ((unary_le' (size.comp lo) (size.comp hi)).ite (lo.prod hi) (hi.prod lo)).of_enc_eq
  intro p
  simp only [sides,Function.comp_apply,decide_eq_true_eq]
  rfl

theorem restrict_poly : ComputableInPolyTime (fun q : Closed × Clause Nat => restrict q.1 q.2)
    (encPair AN R) AN := by
  let core := fst AN R
  let neg := AffineClauseVolume.deny_poly.comp (snd AN R)
  exact (listAppend' neg core.fst').prod core.snd'

theorem prefix_poly : ComputableInPolyTime (fun q : Closed × Clause Nat => conditioned q.1 q.2)
    (encPair AN R) AN := AffineUnitPropagation.normalize_poly.comp restrict_poly

theorem blocked_poly : ComputableInPolyTime (fun q : Closed × Clause Nat => blocked q.1 q.2)
    (encPair AN R) B := AffineUnitPropagation.refute_poly.comp restrict_poly

theorem through_poly : ComputableInPolyTime (fun q : Closed × (CNF Nat × Clause Nat) =>
    through q.1 q.2.1 q.2.2) (encPair AN (encPair C R)) B := by
  let check := blocked_poly.comp ((fst (encPair AN C) R).fst'.prod (snd (encPair AN C) R))
  let loop := allWithInput (test := fun (q : Closed × CNF Nat) r => blocked q.1 r) (snd AN C) check
  let plain := fst AN (encPair C R)
  let data := snd AN (encPair C R)
  exact loop.comp ((prefix_poly.comp (plain.prod data.snd')).prod data.fst')

theorem factoredBy_poly {check : ThroughCheck}
    (native : ComputableInPolyTime (fun q : Closed × (CNF Nat × Clause Nat) =>
      check q.1 q.2.1 q.2.2) (encPair AN (encPair C R)) B) : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input =>
    factoredBy check q.1 q.2) (encPair A U) B := by
  let I := encPair AN (encPair C C)
  let state := fst I R
  let row := snd I R
  let ask := native.comp (state.fst'.prod (state.snd'.snd'.prod row))
  let list := allWithInput (test := fun (q : Closed × (CNF Nat × CNF Nat)) r =>
      check q.1 q.2.2 r) (snd AN (encPair C C)).fst' ask
  let board := fst A U
  let pivot := snd A U
  exact list.comp ((board.prod (outside_poly.comp pivot)).prod (sides_poly.comp pivot))

theorem factored_poly : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input =>
    factored q.1 q.2) (encPair A U) B := factoredBy_poly through_poly

attribute [local irreducible] factoredBy safe in
theorem criterion_poly : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input =>
    criterion q.1 q.2) (encPair A U) B := by
  apply (factored_poly.ite (const true) safe_poly).of_enc_eq
  intro q
  simp only [criterion]
  cases factored q.1 q.2 <;> rfl

attribute [local irreducible] reduceCore peelBy criterion in
theorem reduceCore_poly : ComputableInPolyTime (fun q : Plan × Closed => reduceCore q.1 q.2)
    (encPair PlanEnc AN) AN := by
  let core := snd PlanEnc AN
  let board := core.fst'
  let seeds := deltaSeeds_poly.comp (fst PlanEnc AN)
  let args := (board.prod seeds).prod core.snd'
  have bounded := peelBy_poly (rule := criterion) criterion_poly
  exact (board.prod (bounded.comp args)).of_enc_eq (fun q => by rw [reduceCore]; rfl)

attribute [local irreducible] observe reduceCore AffineInterface.solveClosed solveClosed in
theorem solveClosed_poly : ComputableInPolyTime (fun q : Plan × Closed => solveClosed q.1 q.2)
    (encPair PlanEnc AN) O := by
  let plan := fst PlanEnc AN
  let reduced := reduceCore_poly.comp (plan.prod observe_poly)
  exact (AffineInterface.solveClosed_poly.comp (plan.prod reduced)).of_enc_eq (fun q => by rw [solveClosed]; rfl)

attribute [local irreducible] solvePlan solveClosed closeCore in
theorem solvePlan_poly : ComputableInPolyTime solvePlan PlanEnc O := by
  let branch := (snd C (encPair Posts PS)).snd'
  have empty : ComputableInPolyTime (List.isEmpty (α := Keys)) PS B := by fun_prop
  let closed := closeCore_poly.comp (fst C (encPair Posts PS))
  let ask := solveClosed_poly.comp ((id' (encIn := PlanEnc)).prod closed)
  exact ((empty.comp branch).ite (const (some false)) ask).of_enc_eq (fun q => by rw [solvePlan]; rfl)

attribute [local irreducible] run solvePlan makePlan in
theorem run_poly : ComputableInPolyTime run Q O := by
  let program := (valid_poly.comp (fst E R)).ite (solvePlan_poly.comp makePlan_poly) (const none)
  exact program.of_enc_eq (fun q => by rw [run]; rfl)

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

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

