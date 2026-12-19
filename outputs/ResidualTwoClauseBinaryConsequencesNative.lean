import ResidualTwoClauseBinaryBatch
import ResidualSeedDomainClauseClosureNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open BranchAgreement (Lit)
open ImplicationCover (Oracle)

set_option maxHeartbeats 750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev O := GuardImplicationTable.encOracle
private abbrev K := encPair R R
private abbrev Q := encPair C K
private abbrev P := encPair O R
private abbrev A := encPair P K
private abbrev F := encPair O C
private abbrev E := encPair F R

private theorem full_poly : ComputableInPolyTime full Q C :=
  listAppend' (fst C K) (cons' (snd C K).fst' (cons' (snd C K).snd' (const [])))

private theorem denial_poly : ComputableInPolyTime denial R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

private theorem available_poly : ComputableInPolyTime (fun p : (Oracle × Clause Nat) × Clause Nat =>
    available p.1.1 p.1.2 p.2) (encPair P R) R := by
  let src := encPair P R
  let head := (fst src L).fst'
  let test := ProjectedPins.Shared.extend_poly.comp
    ((head.fst'.prod (snd src L)).prod head.snd')
  exact filterWithInput (snd P R) test

private theorem compatiblePair_poly : ComputableInPolyTime (fun p : Oracle × Rows =>
    compatiblePair p.1 p.2.1 p.2.2) (encPair O K) B := by
  let I := encPair O K
  let X := encPair I L
  let head := fst X L
  let test := ProjectedPins.Shared.compatible_poly.comp
    (head.fst'.fst'.prod (head.snd'.prod (snd X L)))
  have compatibleWithSome : ComputableInPolyTime (fun p : (Oracle × Rows) × Lit =>
      p.1.2.2.any (ProjectedPins.Shared.compatible p.1.1 p.2)) X B :=
    anyWithInput (fst I L).snd'.snd' test
  exact anyWithInput (snd O K).fst' compatibleWithSome

theorem joint_poly : ComputableInPolyTime (fun p : (Oracle × Clause Nat) × Rows =>
    joint p.1.1 p.1.2 p.2) A B := by
  let q := fst P K
  let r := snd P K
  let lists := (available_poly.comp (q.prod r.fst')).prod (available_poly.comp (q.prod r.snd'))
  exact bool_and' (ImplicationCover.check_poly.comp q) (compatiblePair_poly.comp (q.fst'.prod lists))

theorem impliesRow_poly : ComputableInPolyTime (fun p : (Oracle × Rows) × Clause Nat =>
    impliesRow p.1.1 p.1.2 p.2) (encPair (encPair O K) R) B := by
  let head := fst (encPair O K) R
  let pins := denial_poly.comp (snd (encPair O K) R)
  exact bool_not.comp (joint_poly.comp ((head.fst'.prod pins).prod head.snd'))

private theorem candidates_poly : ComputableInPolyTime candidates C C :=
  (ConsequenceClosure.shortWords_poly L 2).comp GuardImplicationTable.vertices_poly

attribute [local irreducible] impliesRow full candidates GuardImplicationTable.build ComputableInPolyTime in
theorem hull_poly : ComputableInPolyTime hull Q C := by
  let I := encPair O Q
  let head := fst I R
  let rows := candidates_poly.comp ((full_poly).comp (snd O Q))
  let test := impliesRow_poly.comp ((head.fst'.prod head.snd'.snd').prod (snd I R))
  let choose := filterWithInput (test := fun (p : Oracle × Query) r => impliesRow p.1 p.2.2 r) rows test
  exact choose.comp ((GuardImplicationTable.build_poly.comp (fst C K)).prod id')

private theorem covered_poly : ComputableInPolyTime (fun p : CNF Nat × Rows => covered p.1 p.2)
    (encPair C K) B := by
  let ctx := fst O K
  let rs := snd O K
  let left := bool_not.comp (ImplicationCover.falsifiable_poly.comp (ctx.prod rs.fst'))
  let right := bool_not.comp (ImplicationCover.falsifiable_poly.comp (ctx.prod rs.snd'))
  exact (bool_and' left right).comp ((GuardImplicationTable.build_poly.comp (fst C K)).prod (snd C K))

attribute [local irreducible] hull covered ComputableInPolyTime in
theorem replace_poly : ComputableInPolyTime replace Q (encOption C) := by
  let small := (computableInPolyTime_all_length_le 2).comp (fst C K)
  let left := fst C K
  let test := covered_poly.comp (left.prod (snd C K))
  let useHull := test.ite ((optionSome C).comp left) (const none)
  exact small.ite (useHull.comp (hull_poly.prod (snd C K))) (const none)

private theorem blockedPartners_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat =>
    blockedPartners p.1 p.2) F B := by
  let I := encPair F R
  let head := fst I R
  let pair := compatiblePair_poly.comp (head.fst'.fst'.prod (head.snd'.prod (snd I R)))
  have blocked : ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Clause Nat =>
      p.1.2.any fun s => !compatiblePair p.1.1 p.2 s) I B :=
    anyWithInput (fst F R).snd' (bool_not.comp pair)
  exact anyWithInput (snd O C) blocked

theorem learns_poly : ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Clause Nat =>
    learns p.1.1 p.1.2 p.2) E B := by
  let h := fst F R
  let pins := h.fst'.prod (snd F R)
  let q := fst E R
  let frame := q.fst'.fst'.prod q.snd'
  let options := mapWithInput (f := fun (p : (Oracle × CNF Nat) × Clause Nat) r =>
    available p.1.1 p.2 r) h.snd' (available_poly.comp (frame.prod (snd E R)))
  let rejects := blockedPartners_poly.comp (h.fst'.prod options)
  exact (bool_and' (ImplicationCover.check_poly.comp pins) rejects).comp
    ((fst F R).prod (denial_poly.comp (snd F R)))

attribute [local irreducible] learns candidates GuardImplicationTable.build ComputableInPolyTime in
theorem learned_poly : ComputableInPolyTime learned C C := by
  let LQ := encPair F C
  let t := fst LQ R
  let small := filter (unary_le' (length_list L) (const 2))
  let wide := filter (unary_lt' (const 2) (length_list L))
  let frame := (GuardImplicationTable.build_poly.comp small).prod wide
  let checks := learns_poly.comp (t.fst'.prod (snd LQ R))
  exact (filterWithInput (test := fun (p : (Oracle × CNF Nat) × CNF Nat) q => learns p.1.1 p.1.2 q)
    (snd F C) checks).comp
    (frame.prod candidates_poly)

theorem enrich_poly : ComputableInPolyTime enrich C C :=
  listAppend' id' learned_poly

theorem align_poly : ComputableInPolyTime align C C :=
  ((computableInPolyTime_all_length_le 2).ite id' enrich_poly).comp ClauseMinimum.normalize_poly

theorem resolve_poly : ComputableInPolyTime resolve C (encOption B) :=
  ClauseMinimum.resolve_poly.comp align_poly

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) resolve_poly
    ClauseMinimum.attempt_poly ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  cases h : resolve f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
