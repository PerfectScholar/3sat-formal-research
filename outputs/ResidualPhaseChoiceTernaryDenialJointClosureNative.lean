import ResidualPhaseChoiceTernaryDenialJointClosure
import ResidualPhaseChoiceTernaryDenialClosureNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure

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
private abbrev PlanCode := encPair G Js
private abbrev StageCode := encPair T Js
private abbrev K := encPair PlanCode StageCode
private abbrev Q := encList G
private abbrev F := encPair S Q
private abbrev O := encOption B

set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

theorem expanded_poly :
    ComputableInPolyTime (fun a : Plan × Stage => expanded a.1 a.2) K S := by
  let p := fst PlanCode StageCode
  let s := snd PlanCode StageCode
  have old := p.fst'.prod s.fst'
  exact Closure.context_poly.comp ((old.prod p.snd').prod s.snd')

attribute [local irreducible] expanded MatchingRefutationStore.sweep in
theorem pair_stage_poly :
    ComputableInPolyTime (fun a : Plan × Stage => pairStage a.1 a.2) K F :=
  MatchingRefutationStore.sweep_poly.comp expanded_poly

theorem project_poly : ComputableInPolyTime (fun a : Relation × Relation => project a.1 a.2) (encPair T T) T :=
  filterWithInput (test := fun (a : Relation × Relation) e => a.2.contains e)
    (fst T T) (contains (fst (encPair T T) E).snd' (snd (encPair T T) E))

attribute [local irreducible] Closure.queries MatchingRefutationStore.harvest in
theorem new_reasons_poly :
    ComputableInPolyTime (fun a : MatchingRefutationStore.Frame × List Entry => newReasons a.1 a.2)
      (encPair F Js) Q := by
  let f := fst F Js
  let xs := snd F Js
  have queries := Closure.queries_poly.comp (f.fst'.prod xs)
  exact MatchingRefutationStore.harvest_poly.comp ((f.fst'.snd'.prod f.snd').prod queries)

attribute [local irreducible] newReasons query MatchingRefutationStore.recalled in
theorem keep_triples_poly :
    ComputableInPolyTime (fun a : MatchingRefutationStore.Frame × List Entry => keepTriples a.1 a.2)
      (encPair F Js) Js := by
  let k := encPair F Js
  let data := encPair k Q
  let f := fst data J
  let t := snd data J
  let q := query_poly.comp (f.fst'.fst'.fst'.prod t)
  let answer := MatchingRefutationStore.recalled_poly.comp (f.snd'.prod q)
  have keep := filterWithInput
    (test := fun (a : (MatchingRefutationStore.Frame × List Entry) × MatchingRefutationStore.Store) t =>
      !MatchingRefutationStore.recalled a.2 (query a.1.1.1 t))
    (fst k Q).snd' (bool_not.comp answer)
  exact keep.comp (id'.prod new_reasons_poly)

attribute [local irreducible] project keepTriples in
theorem apply_stage_poly :
    ComputableInPolyTime (fun a : MatchingRefutationStore.Frame × Stage => applyStage a.1 a.2)
      (encPair F StageCode) StageCode := by
  let f := fst F StageCode
  let s := snd F StageCode
  exact (project_poly.comp (s.fst'.prod f.fst'.snd')).prod (keep_triples_poly.comp (f.prod s.snd'))

attribute [local irreducible] applyStage pairStage in
theorem advance_poly : ComputableInPolyTime (fun a : Plan × Stage => advance a.1 a.2) K StageCode :=
  apply_stage_poly.comp (pair_stage_poly.prod (snd PlanCode StageCode))

theorem rank_poly : ComputableInPolyTime rank StageCode encUnary :=
  unary_add' ((length_list E).comp (fst T Js)) ((length_list J).comp (snd T Js))

attribute [local irreducible] advance in
theorem close_poly : ComputableInPolyTime (fun a : Plan × Stage => close a.1 a.2) K StageCode := by
  let initial := snd PlanCode StageCode
  let count := rank_poly.comp initial
  exact (iterateWith_spec (fst PlanCode StageCode) count initial advance_poly
    (fun a _ s => s.1.Sublist a.2.1 ∧ s.2.Sublist a.2.2)
    (fun _ => ⟨List.Sublist.refl _,List.Sublist.refl _⟩)
    (fun p _ xs _ old => ⟨(advance_subsets p.1 xs).1.trans old.1,(advance_subsets p.1 xs).2.trans old.2⟩)
    initial.polyBounded_length (fun a n s ran sub => by
      have rel : (T s.1).length ≤ (T a.2.1).length := length_encList_sublist E sub.1
      have pending : (Js s.2).length ≤ (Js a.2.2).length := length_encList_sublist J sub.2
      change (StageCode s).length ≤ (StageCode a.2).length
      rw [length_encPair,length_encPair]
      omega)).1

attribute [local irreducible] pairStage close Closure.bank MatchingRefutationStore.sweep in
theorem prepare_poly : ComputableInPolyTime prepare S S := by
  let data := fst S Js
  let bank := snd S Js
  have p := data.fst'.prod bank
  have initial := data.snd'.prod bank
  have final := close_poly.comp (p.prod initial)
  have output := (pair_stage_poly.comp (p.prod final)).fst'
  exact output.comp ((id'.prod Closure.bank_poly).comp MatchingRefutationStore.sweep_poly.fst')

attribute [local irreducible] prepare MatchingRefutationStore.follow Closure.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  have solved := MatchingRefutationStore.follow_poly.comp (snd S S)
  have fallback := Closure.follow_poly.comp (fst S S)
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

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure
