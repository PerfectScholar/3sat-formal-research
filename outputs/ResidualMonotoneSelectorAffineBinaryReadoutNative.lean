import ResidualMonotoneSelectorAffineBinaryReadoutSolve
import ResidualMonotoneSelectorAffineCollectivePeelNative
import ResidualAffinePhaseMaskSeedBinaryNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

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

open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

private abbrev Stamp := encPair N XORSAT.Dense.encRow
private abbrev StampList := encList Stamp
private abbrev CatalogEnc := encPair V StampList
private abbrev CacheEnc := encPair CatalogEnc C

theorem rowCode_poly : ComputableInPolyTime (fun q : SeedBinary.Catalog × Clause Nat => rowCode q.1 q.2)
    (encPair CatalogEnc R) (encOption C) := by
  let I := encPair CatalogEnc R
  let args := (fst I L).fst'.prod (snd I L)
  let readings := mapWithInput (f := fun (q : SeedBinary.Catalog × Clause Nat) l => SeedBinary.read q.1 l)
    (snd CatalogEnc R) (SeedBinary.read_poly.comp args)
  exact SeedBinary.encode_poly.comp readings

theorem binaryRows_poly : ComputableInPolyTime (fun q : SeedBinary.Catalog × CNF Nat => binaryRows q.1 q.2)
    (encPair CatalogEnc C) C := by
  let I := encPair CatalogEnc C
  let out := rowCode_poly.comp ((fst I R).fst'.prod (snd I R))
  let use := optionGetDWithInput out (const [])
  let rows := mapWithInput (f := fun (q : SeedBinary.Catalog × CNF Nat) r => (rowCode q.1 r).getD [])
    (snd CatalogEnc C) use
  exact ((flatten R).comp rows).of_enc_eq (fun _ => rfl)

theorem demands_poly : ComputableInPolyTime demands R C := by
  let lit := id' (encIn := L)
  let opposite := lit.fst'.prod (bool_not.comp lit.snd')
  exact map (cons' opposite (const []))

theorem board_poly : ComputableInPolyTime (fun q : Closed × CNF Nat => board q.1 q.2)
    (encPair AN C) A := by
  let core := fst AN C
  let rows := listAppend' core.snd' (snd AN C)
  exact SeedBinary.extend_poly.comp (core.fst'.prod rows)

attribute [local irreducible] board binaryRows SignedAffineStamps.analyze build in
theorem build_poly : ComputableInPolyTime (fun q : Closed × CNF Nat => build q.1 q.2)
    (encPair AN C) CacheEnc := by
  let stampData := encPair B StampList
  let info := encPair V stampData
  let names := AffineRows.labels_poly.comp board_poly
  let analysis := SignedAffineStamps.analyze_poly.comp board_poly
  let body := (fst AN C).snd'
  let stage := body.prod (names.prod analysis)
  let context := snd C info
  let d := context.fst'.prod context.snd'.snd'
  let cat := d.prod (fst C info)
  let code := context.snd'.fst'.ite (binaryRows_poly.comp cat) (const [[]])
  exact ((d.prod code).comp stage).of_enc_eq (fun q => by rw [build]; rfl)

theorem binaryRefute_poly : ComputableInPolyTime (fun q : Cache × Clause Nat => binaryRefute q.1 q.2)
    (encPair CacheEnc R) B := by
  let base := fst CacheEnc R
  let req := demands_poly.comp (snd CacheEnc R)
  let added := binaryRows_poly.comp (base.fst'.prod req)
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (listAppend' base.snd' added))

attribute [local irreducible] binaryRefute blocked test in
theorem test_poly : ComputableInPolyTime (fun q : (Closed × Cache) × Clause Nat => test q.1.1 q.1.2 q.2)
    (encPair (encPair AN CacheEnc) R) B := by
  let ctx := fst (encPair AN CacheEnc) R
  let s := snd (encPair AN CacheEnc) R
  let binary := binaryRefute_poly.comp (ctx.snd'.prod s)
  let old := blocked_poly.comp (ctx.fst'.prod s)
  apply (binary.ite (const true) old).of_enc_eq
  intro q
  simp only [test,Function.comp_apply]
  cases binaryRefute q.1.2 q.2 <;> rfl

attribute [local irreducible] conditioned build test throughBinary in
theorem throughBinary_poly : ComputableInPolyTime (fun q : Closed × (CNF Nat × Clause Nat) =>
    throughBinary q.1 q.2.1 q.2.2) (encPair AN (encPair C R)) B := by
  let I := encPair (encPair AN CacheEnc) C
  let state := fst I R
  let s := snd I R
  let ask := test_poly.comp (state.fst'.prod s)
  let tests := allWithInput (test := fun (q : (Closed × Cache) × CNF Nat) r => test q.1.1 q.1.2 r)
    (snd (encPair AN CacheEnc) C) ask
  let J := encPair AN C
  let core := fst AN (encPair C R)
  let input := snd AN (encPair C R)
  let saved := prefix_poly.comp (core.prod input.snd')
  let withRows := saved.prod input.fst'
  let fixed := (fst AN C).prod build_poly
  let ready := ((fixed.prod (snd AN C)).comp withRows : ComputableInPolyTime
    (fun q : Closed × (CNF Nat × Clause Nat) =>
      ((conditioned q.1 q.2.2,build (conditioned q.1 q.2.2) q.2.1),q.2.1))
    (encPair AN (encPair C R)) I)
  exact (tests.comp ready).of_enc_eq (fun q => by rw [throughBinary]; rfl)

attribute [local irreducible] factoredBy safe criterion in
theorem criterion_poly : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input =>
    criterion q.1 q.2) (encPair A U) B := by
  let faster := factoredBy_poly (check := throughBinary) throughBinary_poly
  apply (faster.ite (const true) safe_poly).of_enc_eq
  intro q
  rw [criterion]
  cases factoredBy throughBinary q.1 q.2 <;> rfl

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

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

