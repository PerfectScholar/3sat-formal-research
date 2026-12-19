import ResidualPhaseChoiceTernaryDenialClosure
import ResidualPhaseChoiceTernaryDenialNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Ternary (Entry)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev J := encPair V (encPair V V)
private abbrev Js := encList J
private abbrev K := encPair S Js
private abbrev Q := encList G
private abbrev O := encOption B

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

theorem bank_poly : ComputableInPolyTime bank S Js :=
  (AutarkyProfile.dedup_poly J).comp candidates_poly

theorem learned_poly :
    ComputableInPolyTime (fun a : Problem × List Entry => learned a.1 a.2) (encPair K Js) Js := by
  let f := fst (encPair K Js) J
  let t := snd (encPair K Js) J
  exact filterWithInput (test := fun (a : Problem × List Entry) t => !a.2.contains t)
    (fst K Js).snd' (bool_not.comp (contains f.snd' t))

attribute [local irreducible] learned compile in
theorem context_poly :
    ComputableInPolyTime (fun a : Problem × List Entry => context a.1 a.2) (encPair K Js) S :=
  compile_poly.comp ((fst K Js).fst'.prod learned_poly)

theorem queries_poly :
    ComputableInPolyTime (fun p : State × List Entry => queries p.1 p.2) K Q := by
  let args := fst K J
  let t := snd K J
  have all := mapWithInput (f := fun (p : State × List Entry) t => query p.1 t)
    (snd S Js) (query_poly.comp (args.fst'.prod t))
  exact (AutarkyProfile.dedup_poly G).comp all

attribute [local irreducible] queries MatchingRefutationStore.harvest in
theorem reasons_poly :
    ComputableInPolyTime (fun p : State × List Entry => reasons p.1 p.2) K Q :=
  MatchingRefutationStore.harvest_poly.comp
    (((fst S Js).snd'.prod (const (encOut := Q) [])).prod queries_poly)

attribute [local irreducible] reasons query MatchingRefutationStore.recalled in
theorem refine_bank_poly :
    ComputableInPolyTime (fun a : State × List Entry => refineBank a.1 a.2) K Js := by
  let data := encPair K Q
  let f := fst data J
  let t := snd data J
  let q := query_poly.comp (f.fst'.fst'.prod t)
  let yes := MatchingRefutationStore.recalled_poly.comp (f.snd'.prod q)
  have keep := filterWithInput
    (test := fun (a : (State × List Entry) × MatchingRefutationStore.Store) t =>
      !MatchingRefutationStore.recalled a.2 (query a.1.1 t))
    (fst K Q).snd' (bool_not.comp yes)
  exact keep.comp (id'.prod reasons_poly)

attribute [local irreducible] context refineBank in
theorem advance_poly :
    ComputableInPolyTime (fun a : Problem × List Entry => advance a.1 a.2) (encPair K Js) Js :=
  refine_bank_poly.comp (context_poly.prod (snd K Js))

attribute [local irreducible] advance in
theorem close_poly : ComputableInPolyTime close K Js := by
  let initial := snd S Js
  have count := (length_list J).comp initial
  exact (iterateWith_spec id' count initial advance_poly
    (fun p _ xs => xs.Sublist p.2) (fun p => List.Sublist.refl p.2)
    (fun p _ xs _ old => (advance_sublist p xs).trans old) initial.polyBounded_length
    (fun _ _ _ _ old => length_encList_sublist J old)).1

attribute [local irreducible] context close bank MatchingRefutationStore.sweep in
theorem prepare_poly : ComputableInPolyTime prepare S S := by
  have final := context_poly.comp (id'.prod close_poly)
  exact final.comp ((id'.prod bank_poly).comp MatchingRefutationStore.sweep_poly.fst')

attribute [local irreducible] prepare MatchingRefutationStore.follow TernaryDenial.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  have solved := MatchingRefutationStore.follow_poly.comp (snd S S)
  have fallback := TernaryDenial.follow_poly.comp (fst S S)
  have result := optionElimWithInput (body := fun (_ : State × State) b => some b)
    solved fallback ((optionSome B).comp (snd k B))
  apply (result.comp (id'.prod prepare_poly)).of_enc_eq
  intro s
  cases h : MatchingRefutationStore.follow (prepare s) <;> simp [follow,h]

attribute [local irreducible] follow in
theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  have solver : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => follow (start p.1 p.2))
      (encPair C C) O := follow_poly.comp start_poly
  unfold run
  exact blocked.ite (const (some true)) solver

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Closure
