import ResidualAffinePhaseMaskPairHalfSolver
import ResidualAffinePhaseMaskRankOneClosureNative
import ResidualRelativeAffineUnionNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open SharedXORFactors

set_option maxHeartbeats 1200000

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev P := encPair R R
private abbrev A := encPair G P
private abbrev M := encOption E
private abbrev H := encPair P E
private abbrev O := encOption H

theorem term_poly : ComputableInPolyTime term R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

private theorem deny_poly : ComputableInPolyTime AffineClauseVolume.deny R G := by
  have flip : ComputableInPolyTime AffineClauseVolume.opposite L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact map (AffineClauseLearning.pin_poly.comp flip)

theorem eligible_poly : ComputableInPolyTime eligible (encPair G R) B :=
  (bool_not.comp (optionIsSome RankOneClosure.inspect_poly)).of_enc_eq (fun p => by
    unfold eligible
    cases reply : RankOneClosure.inspect p <;> simp [Function.comp_apply,reply,Option.isNone])

private theorem disjoint_poly :
    ComputableInPolyTime (fun p : Equations × Pair => !AffineClauseVolume.compatibleDenials p) A B := by
  let p := snd G P
  let F := fst G P
  have both := listAppend' (listAppend' (deny_poly.comp p.fst') (deny_poly.comp p.snd')) F
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp both)

theorem ready_poly : ComputableInPolyTime ready A B := by
  let p := snd G P
  let F := fst G P
  have left := eligible_poly.comp (F.prod p.fst')
  have right := eligible_poly.comp (F.prod p.snd')
  exact bool_and' (bool_and' left right) disjoint_poly

theorem build_poly : ComputableInPolyTime (fun p : Equations × Pair => build p.1 p.2.1 p.2.2)
    A (encOption G) := by
  let p := snd G P
  exact AffineUnion.pair_poly.comp ((fst G P).prod ((term_poly.comp p.fst').prod (term_poly.comp p.snd')))

private theorem negate_poly : ComputableInPolyTime AffineWidthTwo.negate E E := by
  have names : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop
  have rhs : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop
  exact encAffineEquation_mk_polyTime N names (bool_not.comp rhs)

theorem complement_poly : ComputableInPolyTime complement (encPair G G) M :=
  optionMapWithInput (f := fun (_ : Equations × Equations) e => AffineWidthTwo.negate e)
    AffineFrameRankOne.one_poly (negate_poly.comp (snd (encPair G G) E))

attribute [local irreducible] build complement in
private theorem successful_poly : ComputableInPolyTime
    (fun p : Equations × Pair => (build p.1 p.2.1 p.2.2).bind fun G => complement (p.1,G)) A M := by
  let next := complement_poly.comp ((fst A G).fst'.prod (snd A G))
  have result := optionElimWithInput (body := fun (p : Equations × Pair) G => complement (p.1,G))
    build_poly (const none) next
  exact result.of_enc_eq (fun p => by cases build p.1 p.2.1 p.2.2 <;> rfl)

theorem inspect_poly : ComputableInPolyTime inspect A M := ready_poly.ite successful_poly (const none)

theorem inspectEligible_poly : ComputableInPolyTime inspectEligible A M :=
  disjoint_poly.ite successful_poly (const none)

theorem pairs_poly : ComputableInPolyTime pairs C (encList P) := by
  let i := encPair C R
  let outer := fst i R
  have withRow := mapWithInput (f := fun (p : CNF Nat × Row) d => (p.2,d)) (fst C R)
    (outer.snd'.prod (snd i R))
  have all := mapWithInput (f := fun (f : CNF Nat) c => f.map fun d => (c,d))
    id' withRow
  exact (flatten P).comp all

theorem offer_poly : ComputableInPolyTime (fun p : Equations × Pair => offer p.1 p.2) A O :=
  optionMapWithInput (f := fun (p : Equations × Pair) e => (p.2,e)) inspectEligible_poly
    ((fst A E).snd'.prod (snd A E))

theorem pending_poly : ComputableInPolyTime pending Q C := by
  let q := fst Q R
  exact filterWithInput (test := fun (q : Query) c => eligible (q.1,c))
    (snd G C) (eligible_poly.comp (q.fst'.prod (snd Q R)))

attribute [local irreducible] offer pairs pending in
theorem offers_poly : ComputableInPolyTime offers Q (encList O) := by
  have candidates : ComputableInPolyTime (fun q : Query => pairs (pending q)) Q (encList P) :=
    pairs_poly.comp pending_poly
  have input : ComputableInPolyTime (fun p : Query × Pair => (p.1.1,p.2)) (encPair Q P) A :=
    ((fst Q P).fst').prod (snd Q P)
  have hit : ComputableInPolyTime (fun p : Query × Pair => offer p.1.1 p.2) (encPair Q P) O :=
    offer_poly.comp input
  unfold offers
  exact mapWithInput (f := fun (q : Query) p => offer q.1 p) candidates hit

private theorem first_poly : ComputableInPolyTime (fun xs : List (Option Hit) => xs.findSome? id) (encList O) O := by
  let input := encList O
  have marked := optionIsSome (snd input O)
  have selected := findWithInput (test := fun (_ : List (Option Hit)) h => h.isSome) id' marked
  have first := optionElimWithInput (body := fun (_ : List (Option Hit)) h => h)
    selected (const (encOut := O) (none : Option Hit)) (snd input O)
  exact first.of_enc_eq (fun xs => congrArg O (by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      cases head with
      | none => simpa using ih
      | some h => simp))

theorem select_poly : ComputableInPolyTime select Q O := first_poly.comp offers_poly

theorem insert_poly : ComputableInPolyTime (fun p : Query × Hit => insert p.1 p.2) (encPair Q H) Q := by
  let input := encPair Q H
  let assigned := (fst input R).snd'.fst'
  let c := snd input R
  have different := bool_and' (bool_not.comp (beq c assigned.fst')) (bool_not.comp (beq c assigned.snd'))
  have keep := filterWithInput (test := fun (p : Query × Hit) c => c != p.2.1.1 && c != p.2.1.2)
    (fst Q H).snd' different
  exact (cons' (snd Q H).snd' (fst Q H).fst').prod keep

theorem fuse_poly : ComputableInPolyTime fuse Q Q :=
  optionElimWithInput (body := insert) select_poly id' insert_poly

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) :=
  RankOneClosure.solve_poly.comp (fuse_poly.comp RankOneClosure.close_poly)

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe (encOption B) := by
  have program : ComputableInPolyTime (fun p : Probe => solve (compileMixed p)) encProbe (encOption B) :=
    solve_poly.comp compileMixed_poly
  exact program.of_enc_eq (fun _ => rfl)

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have pin := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' pin q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf
