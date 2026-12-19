import ResidualAffineDenialOrbitProjectionFeedback
import ResidualAffineDenialOrbitPairProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn)
open AffineClauseLearning (pin_poly)

set_option maxHeartbeats 5200000
set_option maxRecDepth 23500
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev R := encPair N N
private abbrev D := encPair B B
private abbrev H := encPair R D
private abbrev Hs := encList H
private abbrev L := encPair N B
private abbrev C := encList L
private abbrev Fm := encCNF
private abbrev T := encPair G (encList encBits)
private abbrev Ts := encList T
private abbrev F := encPair (encPair G G) encBits
private abbrev I := encPair F Ts
private abbrev P := encPair I Hs
private abbrev A := encPair P Hs
private abbrev S := encPair B Hs
private abbrev St := encPair B Fm

theorem catalogue_poly : ComputableInPolyTime catalogue I Hs := by
  let one := (fst R D).prod (snd R D)
  let collect := mapWithInput (f := fun s b => (s,b)) (const choices) one
  exact flatMapWithInput (f := fun (_ : Feedback.Input) s => choices.map (Prod.mk s))
    scopes_poly (collect.comp (snd I R))

theorem row_poly : ComputableInPolyTime row H C := by
  let s := fst R D
  let b := snd R D
  let l := s.fst'.prod (bool_not.comp b.fst')
  let r := s.snd'.prod (bool_not.comp b.snd')
  exact cons' l (cons' r (const []))

theorem table_poly : ComputableInPolyTime table H T := by
  let s := fst R D
  let b := snd R D
  let names := encList N
  let left := encAffineEquation_mk_polyTime N (cons' s.fst' (const (encOut := names) [])) (const false)
  let right := encAffineEquation_mk_polyTime N (cons' s.snd' (const (encOut := names) [])) (const false)
  let word := listToBits.comp (cons' b.fst' (cons' b.snd' (const [])))
  exact (cons' left (cons' right (const []))).prod (cons' word (const []))

theorem known_poly : ComputableInPolyTime (fun p : Program × List Job => known p.1 p.2) A Hs := by
  let todo := (fst A H).snd'
  let j := snd A H
  exact filterWithInput (test := fun (p : Program × List Job) j => !p.2.contains j) (fst P Hs).snd'
    (bool_not.comp (contains todo j))

theorem binary_poly : ComputableInPolyTime (fun p : Program × List Job => binary p.1 p.2) A Fm :=
  (map row_poly).comp known_poly

theorem enriched_poly : ComputableInPolyTime (fun p : Program × List Job => enriched p.1 p.2) A I := by
  let input := (fst P Hs).fst'
  let tables := (map table_poly).comp known_poly
  exact input.fst'.prod (listAppend' input.snd' tables)

private theorem pinned_poly :
    ComputableInPolyTime (fun p : Feedback.Input × Job => pinPair p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair I H) I := by
  let input := fst I H
  let job := snd I H
  let left := pin_poly.comp (job.fst'.fst'.prod job.snd'.fst')
  let right := pin_poly.comp (job.fst'.snd'.prod job.snd'.snd')
  let base := CollectiveCover.conditioned_poly.comp input.fst'
  exact (Feedback.bare_poly.comp (cons' left (cons' right base))).prod input.snd'

theorem probe_poly : ComputableInPolyTime (fun p : Feedback.Input × Job => probe p.1 p.2.1 p.2.2) (encPair I H) B :=
  PairClosure.refutes_poly.comp pinned_poly

attribute [local irreducible] enriched probe in
theorem tested_poly : ComputableInPolyTime (fun p : Program × List Job => tested p.1 p.2) A Hs := by
  let prepared := encPair I Hs
  let ctx := fst prepared H
  let flag := probe_poly.comp (ctx.fst'.prod (snd prepared H))
  let pending := filterWithInput (test := fun (p : Feedback.Input × List Job) (j : Job) => !probe p.1 j.1 j.2)
    (snd I Hs) (bool_not.comp flag)
  exact pending.comp (enriched_poly.prod (snd P Hs))

theorem blocks_poly : ComputableInPolyTime (fun p : Program × List Job => blocks p.1 p.2) A B :=
  (dead_poly.comp binary_poly).ite (const true) (PairClosure.refutes_poly.comp enriched_poly)

attribute [local irreducible] blocks tested in
theorem tick_poly :
    ComputableInPolyTime (fun p : Program × LoopState => tick p.1 p.2) (encPair P S) S := by
  let ctx := encPair P S
  let state := snd P S
  let todo := state.snd'
  let input := (fst P S).prod todo
  let halt := (const (encOut := B) true).prod todo
  let blocked := blocks_poly.comp input
  let computed := tested_poly.comp input
  let compare := fst ctx Hs
  let next := snd ctx Hs
  let count := length_list H
  let fewer := unary_lt' (count.comp next) (count.comp compare.snd'.snd')
  let nextStep := fewer.ite ((const (encOut := B) false).prod next) (halt.comp compare)
  refine (state.fst'.ite state (blocked.ite halt
    (nextStep.comp ((id' (encIn := ctx)).prod computed)))).of_enc_eq fun p => ?_
  simp only [tick,Function.comp_apply,decide_eq_true_eq]

private def sizeBound (p : Program × List Job) : Nat := 3 + (Hs p.2).length

private theorem tapeSize {p : Program × List Job} {s : LoopState} (inside : s.2.Sublist p.2) :
    (S s).length ≤ sizeBound p := by
  have fit := length_encList_sublist H inside
  rw [length_encPair,encBool_apply,List.length_singleton]
  exact Nat.add_le_add_left fit 3

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime (fun p : Program × List Job => close p.1 p.2) A S := by
  let todo := snd P Hs
  let fuel := unary_add' ((length_list H).comp todo) (const 1)
  let start := (const (encOut := B) false).prod todo
  have budget : PolyBounded (fun p : Program × List Job => (A p).length) sizeBound :=
    (PolyBounded.const 3).add todo.polyBounded_length
  exact (iterateWith_spec (fst P Hs) fuel start tick_poly
    (fun p _ s => s.2.Sublist p.2) (fun _ => List.Sublist.refl _)
    (fun p _ s _ sub => (tick_sublist p.1 s).trans sub) budget (fun _ _ _ _ sub => tapeSize sub)).1

theorem program_poly : ComputableInPolyTime program I P := id'.prod catalogue_poly

theorem initial_poly : ComputableInPolyTime (fun p : Program × CNF Nat => initial p.1 p.2) (encPair P Fm) Hs := by
  let ctx := fst (encPair P Fm) H
  let c := row_poly.comp (snd (encPair P Fm) H)
  let used := contains ctx.snd' c
  exact filterWithInput (test := fun (p : Program × CNF Nat) j => !p.2.contains (row j))
    (fst P Fm).snd' (bool_not.comp used)

attribute [local irreducible] blocks close in
theorem refineWith_poly :
    ComputableInPolyTime (fun p : Program × CNF Nat => refineWith p.1 p.2) (encPair P Fm) B := by
  let base := fst P Fm
  let closed := close_poly.comp (base.prod initial_poly)
  exact blocks_poly.comp (base.prod closed.snd')

attribute [local irreducible] refineWith in
theorem finish_poly :
    ComputableInPolyTime (fun p : Feedback.Input × Projection.State => finish p.1 p.2) (encPair I St) B := by
  let state := snd I St
  let work := (program_poly.comp (fst I St)).prod state.snd'
  let none := (listIsEmpty' C).comp state.snd'
  exact state.fst'.ite (const true) (none.ite (const false) (refineWith_poly.comp work))

theorem rejects_poly : ComputableInPolyTime rejects I B := finish_poly.comp (id'.prod scan_poly)

#print axioms tested_poly
#print axioms close_poly
#print axioms rejects_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop
