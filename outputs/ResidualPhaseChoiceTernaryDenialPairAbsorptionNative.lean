import ResidualPhaseChoiceTernaryDenialPairAbsorption
import ResidualPhaseChoiceTernaryDenialJointClosureNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption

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

private theorem internal_poly :
    ComputableInPolyTime (fun p : Relation × Entry => TripleExtension.internal p.1 p.2) (encPair T J) B := by
  let r := fst T J
  let t := snd T J
  let a := ChoiceHelly.coherent_choices_poly.comp (r.prod (t.fst'.prod t.snd'.fst'))
  let b := ChoiceHelly.coherent_choices_poly.comp (r.prod (t.fst'.prod t.snd'.snd'))
  let c := ChoiceHelly.coherent_choices_poly.comp (r.prod (t.snd'.fst'.prod t.snd'.snd'))
  exact bool_and' (bool_and' a b) c

theorem viable_poly :
    ComputableInPolyTime (fun p : Relation × List Entry => viable p.1 p.2) (encPair T Js) Js :=
  filterWithInput (test := fun (p : Relation × List Entry) t => TripleExtension.internal p.1 t)
    (snd T Js) (internal_poly.comp ((fst (encPair T Js) J).fst'.prod (snd (encPair T Js) J)))

attribute [local irreducible] viable Closure.learned in
theorem active_poly : ComputableInPolyTime (fun a : Plan × Stage => active a.1 a.2) K Js := by
  let p := fst PlanCode StageCode
  let s := snd PlanCode StageCode
  let old := p.fst'.prod s.fst'
  let lookup := (old.prod p.snd').prod s.snd'
  exact viable_poly.comp (s.fst'.prod (Closure.learned_poly.comp lookup))

attribute [local irreducible] active compile in
theorem expanded_poly : ComputableInPolyTime (fun a : Plan × Stage => expanded a.1 a.2) K S := by
  let p := fst PlanCode StageCode
  let s := snd PlanCode StageCode
  exact compile_poly.comp ((p.fst'.prod s.fst').prod active_poly)

attribute [local irreducible] expanded MatchingRefutationStore.sweep in
theorem pair_stage_poly :
    ComputableInPolyTime (fun a : Plan × Stage => pairStage a.1 a.2) K F :=
  MatchingRefutationStore.sweep_poly.comp expanded_poly

attribute [local irreducible] viable JointClosure.keepTriples in
theorem keep_triples_poly :
    ComputableInPolyTime (fun a : MatchingRefutationStore.Frame × List Entry => keepTriples a.1 a.2)
      (encPair F Js) Js := by
  let f := fst F Js
  let xs := snd F Js
  have viableTriples := viable_poly.comp (f.fst'.snd'.prod xs)
  exact JointClosure.keep_triples_poly.comp (f.prod viableTriples)

attribute [local irreducible] project keepTriples in
theorem apply_stage_poly :
    ComputableInPolyTime (fun a : MatchingRefutationStore.Frame × Stage => applyStage a.1 a.2)
      (encPair F StageCode) StageCode := by
  let f := fst F StageCode
  let s := snd F StageCode
  exact (JointClosure.project_poly.comp (s.fst'.prod f.fst'.snd')).prod (keep_triples_poly.comp (f.prod s.snd'))

attribute [local irreducible] applyStage pairStage in
theorem advance_poly : ComputableInPolyTime (fun a : Plan × Stage => advance a.1 a.2) K StageCode :=
  apply_stage_poly.comp (pair_stage_poly.prod (snd PlanCode StageCode))

attribute [local irreducible] advance in
theorem close_poly : ComputableInPolyTime (fun a : Plan × Stage => close a.1 a.2) K StageCode := by
  let initial := snd PlanCode StageCode
  let count := JointClosure.rank_poly.comp initial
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

attribute [local irreducible] prepare MatchingRefutationStore.follow JointClosure.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  have solved := MatchingRefutationStore.follow_poly.comp (snd S S)
  have fallback := JointClosure.follow_poly.comp (fst S S)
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

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption
