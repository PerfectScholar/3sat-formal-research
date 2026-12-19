import ResidualPhaseChoiceMatchingPairFeedback
import ResidualPhaseChoiceMatchingFeedbackNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPairFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)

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
private abbrev H := encPair D D
private abbrev J := encPair T H
private abbrev K := encPair (encPair T T) S
private abbrev W := encPair S H
private abbrev Q := encPair T S
private abbrev O := encOption B

set_option maxHeartbeats 3200000
attribute [local irreducible] ComputableInPolyTime

theorem boundaries_poly : ComputableInPolyTime boundaries S (encList H) := by
  let p := encPair S D
  let f := fst p D
  let d := snd S D
  let e := snd p D
  have later := filterWithInput (test := fun (p : State × Domain) e => decide (p.2.2 < e.2))
    (fst S D).fst' (unary_lt' f.snd'.snd' e.snd')
  have tagged := mapWithInput (f := fun (p : State × Domain) e => (p.2,e)) later (f.snd'.prod e)
  exact flatMapWithInput (fst G T) tagged

theorem exterior_poly : ComputableInPolyTime (fun p : State × Boundary => exterior p.1 p.2) W S := by
  let s := fst S H
  let b := snd S H
  have dropFirst := others_poly.comp (s.fst'.prod b.fst')
  exact (others_poly.comp (dropFirst.prod b.snd')).prod s.snd'

attribute [local irreducible] exterior in
theorem pieces_poly : ComputableInPolyTime (fun p : State × Boundary => pieces p.1 p.2) W (encList S) := by
  have build := mapWithInput (f := fun (s : State) ns => MatchingComponents.piece s ns)
    MatchingComponents.components_poly MatchingComponents.piece_poly
  exact build.comp exterior_poly

theorem pairs_poly : ComputableInPolyTime (fun p : Relation × Boundary => pairs p.1 p.2) J T := by
  let t := encPair J L
  let f := fst t L
  let x := snd J L
  let y := snd t L
  let a := offer_poly.comp (f.fst'.snd'.fst'.prod f.snd')
  let b := offer_poly.comp (f.fst'.snd'.snd'.prod y)
  have live := allowed_poly.comp (f.fst'.fst'.prod (a.prod b))
  have ys := filterWithInput
    (test := fun (p : (Relation × Boundary) × Lit) y => allowed p.1.1 (offer p.1.2.1 p.2) (offer p.1.2.2 y))
    (fst J L).snd'.snd'.fst' live
  have edges := mapWithInput (f := fun (p : (Relation × Boundary) × Lit) y =>
    (offer p.1.2.1 p.2,offer p.1.2.2 y)) ys (a.prod b)
  exact flatMapWithInput (snd T H).fst'.fst' edges

theorem restrict_row_poly : ComputableInPolyTime
    (fun p : (Relation × Edge) × Domain => restrictRow p.1.1 p.1.2 p.2)
    (encPair (encPair T E) D) D := by
  let i := encPair (encPair T E) D
  let f := fst i L
  let x := snd i L
  let a := offer_poly.comp (f.snd'.prod x)
  let rel := f.fst'.fst'
  let e := f.fst'.snd'
  let okay := bool_and' (allowed_poly.comp (rel.prod (e.fst'.prod a)))
    (allowed_poly.comp (rel.prod (e.snd'.prod a)))
  have vals := filterWithInput (test := fun (p : (Relation × Edge) × Domain) x =>
    allowed p.1.1 p.1.2.1 (offer p.2 x) && allowed p.1.1 p.1.2.2 (offer p.2 x))
    (snd (encPair T E) D).fst' okay
  exact vals.prod (snd (encPair T E) D).snd'

theorem query_poly : ComputableInPolyTime (fun p : (Relation × State) × Edge => query p.1.1 p.1.2 p.2)
    (encPair Q E) G := by
  let f := fst (encPair Q E) D
  let d := snd (encPair Q E) D
  exact mapWithInput (f := fun (p : (Relation × State) × Edge) d => restrictRow p.1.1 p.2 d)
    (fst Q E).snd'.fst' (restrict_row_poly.comp ((f.fst'.fst'.prod f.snd').prod d))

theorem catalogue_poly : ComputableInPolyTime
    (fun p : (Relation × Relation) × State => catalogue p.1.1 p.1.2 p.2) K (encList G) := by
  let a := fst K E
  let e := snd K E
  let key := query_poly.comp ((a.fst'.fst'.prod a.snd').prod e)
  have keys := mapWithInput (f := fun (p : (Relation × Relation) × State) e => query p.1.1 p.2 e)
    (fst (encPair T T) S).snd' key
  exact (AutarkyProfile.dedup_poly G).comp keys

theorem negative_poly : ComputableInPolyTime
    (fun p : (Relation × Relation) × State => negative p.1.1 p.1.2 p.2) K (encList G) := by
  let a := fst K G
  let ds := snd K G
  let answer := MatchingPivot.attempt_poly.comp (ds.prod a.snd'.snd')
  exact filterWithInput (test := fun (p : (Relation × Relation) × State) ds =>
    MatchingPivot.attempt (ds,p.2.2) == some false) catalogue_poly (beq answer (const (encOut := O) (some false)))

attribute [local irreducible] negative query in
theorem rejected_poly : ComputableInPolyTime
    (fun p : (Relation × Relation) × State => rejected p.1.1 p.1.2 p.2) K T := by
  let data := encPair K (encList G)
  let f := fst data E
  let e := snd data E
  let key := query_poly.comp ((f.fst'.fst'.fst'.prod f.fst'.snd').prod e)
  have results := filterWithInput
    (test := fun (p : ((Relation × Relation) × State) × List (List Domain)) e =>
      p.2.contains (query p.1.1.1 p.1.2 e)) (fst K (encList G)).fst'.snd' (contains f.snd' key)
  exact results.comp (id'.prod negative_poly)

attribute [local irreducible] pairs pieces rejected in
theorem local_bans_poly : ComputableInPolyTime (fun p : State × Boundary => localBans p.1 p.2) W T := by
  let i := encPair W T
  let f := fst i S
  let r := snd i S
  let es := pairs_poly.comp ((fst S H).snd'.prod (snd S H))
  let rej := rejected_poly.comp ((f.fst'.fst'.snd'.prod f.snd').prod r)
  have all := flatMapWithInput (f := fun (p : (State × Boundary) × Relation) r => rejected p.1.1.2 p.2 r)
    (pieces_poly.comp (fst W T)) rej
  exact all.comp (id'.prod es)

theorem bans_poly : ComputableInPolyTime bans S T :=
  flatMapWithInput boundaries_poly local_bans_poly

theorem keep_poly : ComputableInPolyTime (fun p : Relation × Edge => keep p.1 p.2) (encPair T E) B := by
  let b := fst T E
  let e := snd T E
  exact bool_not.comp (bool_or' (contains b e) (contains b (e.snd'.prod e.fst')))

attribute [local irreducible] bans keep in
theorem step_poly : ComputableInPolyTime step S S := by
  let t := encPair S T
  let f := fst t E
  let e := snd t E
  have filtered := filterWithInput (test := fun (p : State × Relation) e => keep p.2 e)
    (fst S T).snd' (keep_poly.comp (f.snd'.prod e))
  exact ((fst S T).fst'.prod filtered).comp (id'.prod bans_poly)

theorem step_bits (s : State) : (S (step s)).length ≤ (S s).length := by
  have h : (T (step s).2).length ≤ (T s.2).length := length_encList_sublist E (step_sublist s)
  simpa only [length_encPair,step,Prod.mk.eta,Prod.fst] using
    Nat.add_le_add_left h (2 * (G s.1).length + 1)

theorem sweep_poly : ComputableInPolyTime sweep S S :=
  (iterate_spec ((length_list E).comp (snd G T)) id' step_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (step_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

attribute [local irreducible] sweep MatchingFeedback.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  have solved := MatchingFeedback.follow_poly.comp (snd S S)
  have fallback := MatchingFeedback.follow_poly.comp (fst S S)
  have result := optionElimWithInput (body := fun (_ : State × State) b => some b)
    solved fallback ((optionSome B).comp (snd k B))
  apply (result.comp (id'.prod sweep_poly)).of_enc_eq
  intro s
  cases h : MatchingFeedback.follow (sweep s) <;> simp [follow,h]

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPairFeedback
