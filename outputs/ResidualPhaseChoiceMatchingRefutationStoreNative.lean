import ResidualPhaseChoiceMatchingRefutationStore
import ResidualPhaseChoiceMatchingRelaxationNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRefutationStore

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open MatchingPairFeedback (Boundary)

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
private abbrev Q := encList G
private abbrev F := encPair S Q
private abbrev W := encPair E G
private abbrev Ws := encList W
private abbrev O := encOption B
private abbrev U := encPair S H

set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

attribute [local irreducible] MatchingPairFeedback.pieces MatchingPairFeedback.pairs MatchingPairFeedback.query in
theorem requests_at_poly :
    ComputableInPolyTime (fun p : State × Boundary => requestsAt p.1 p.2) U Ws := by
  let dat := encPair U T
  let group := encPair dat S
  let a := fst group E
  let e := snd group E
  let rel := a.fst'.fst'.fst'.snd'
  let chosen := MatchingPairFeedback.query_poly.comp ((rel.prod a.snd').prod e)
  have packet := mapWithInput (f := fun (p : ((State × Boundary) × Relation) × State) e =>
      (e,MatchingPairFeedback.query p.1.1.1.2 p.2 e))
    (fst dat S).snd' (e.prod chosen)
  have all := flatMapWithInput (f := fun (p : (State × Boundary) × Relation) r =>
      p.2.map fun e => (e,MatchingPairFeedback.query p.1.1.2 r e))
    (MatchingPairFeedback.pieces_poly.comp (fst U T)) packet
  have es := MatchingPairFeedback.pairs_poly.comp ((fst S H).snd'.prod (snd S H))
  exact all.comp (id'.prod es)

theorem requests_poly : ComputableInPolyTime requests S Ws :=
  flatMapWithInput MatchingPairFeedback.boundaries_poly requests_at_poly

theorem catalogue_poly : ComputableInPolyTime catalogue Ws Q :=
  (AutarkyProfile.dedup_poly G).comp (map (snd E G))

theorem covers_poly : ComputableInPolyTime (fun p : Query × Query => covers p.1 p.2) (encPair G G) B := by
  let ctx := encPair G G
  let each := encPair ctx D
  let a := fst each D
  let d := snd each D
  have option := anyWithInput (test := fun (p : (Query × Query) × Domain) d => MatchingRelaxation.rowNarrows p.2 d)
    (fst ctx D).snd' (MatchingRelaxation.row_narrows_poly.comp (a.snd'.prod d))
  exact allWithInput (test := fun (p : Query × Query) d => p.2.any (MatchingRelaxation.rowNarrows d))
    (fst G G) option

theorem recalled_poly :
    ComputableInPolyTime (fun p : Store × Query => recalled p.1 p.2) (encPair Q G) B := by
  let f := fst (encPair Q G) G
  let q := snd (encPair Q G) G
  exact anyWithInput (test := fun (p : Store × Query) old => covers old p.2)
    (fst Q G) (covers_poly.comp (q.prod f.snd'))

theorem trial_poly :
    ComputableInPolyTime (fun p : Relation × Query => trial p.1 p.2) (encPair T G) B := by
  let state := (snd T G).prod (fst T G)
  let fallback := beq (MatchingPivot.attempt_poly.comp state) (const (encOut := O) (some false))
  exact (MatchingRelaxation.refutes_poly.comp state).ite (const true) fallback

theorem visit_poly :
    ComputableInPolyTime (fun p : (Relation × Store) × Query => visit p.1.1 p.1.2 p.2)
      (encPair (encPair T Q) G) Q := by
  let f := fst (encPair T Q) G
  let q := snd (encPair T Q) G
  let cached := recalled_poly.comp (f.snd'.prod q)
  let fresh := trial_poly.comp (f.fst'.prod q)
  exact cached.ite f.snd' (fresh.ite (cons' q f.snd') f.snd')

private theorem visit_bits (rel : Relation) (store : Store) (q : Query) :
    (Q (visit rel store q)).length ≤ (Q store).length + (2 * (G q).length + 1) := by
  unfold visit
  split
  · omega
  · split
    · simp only [encList_cons,List.length_append,length_frame]
      change 2 * (G q).length + 1 + (Q store).length ≤ _
      omega
    · omega

theorem harvest_bits (rel : Relation) (store : Store) (qs : List Query) :
    (Q (harvest rel store qs)).length ≤ (Q store).length + (Q qs).length := by
  induction qs generalizing store with
  | nil => exact Nat.le_add_right _ _
  | cons a xs ih =>
    have h := ih (visit rel store a)
    have v := visit_bits rel store a
    change (Q (harvest rel (visit rel store a) xs)).length ≤ _
    simp only [encList_cons,List.length_append,length_frame]
    change _ ≤ (Q store).length + (2 * (G a).length + 1 + (Q xs).length)
    omega

theorem harvest_poly : ComputableInPolyTime
    (fun p : (Relation × Store) × List Query => harvest p.1.1 p.1.2 p.2)
      (encPair (encPair T Q) Q) Q := by
  let inp := encPair (encPair T Q) Q
  let f := fst (encPair inp Q) G
  have step := visit_poly.comp ((f.fst'.fst'.fst'.prod f.snd').prod (snd (encPair inp Q) G))
  refine foldlWithInput_of_bounded_growth (encA := G) (encL := Q) (encB := Q)
    (list := fun p : (Relation × Store) × List Query => p.2)
    (step := fun p => visit p.1.1) (growth := fun p => 2 * (inp p).length + 1)
    (fst (encPair T Q) Q).snd' ⟨snd (encPair T Q) Q,step,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
  intro p cache q live
  have small := (length_le_encList_of_mem G live).trans (length_le_encPair_right (encPair T Q) Q p)
  change (G q).length ≤ (inp p).length at small
  exact (visit_bits p.1.1 cache q).trans (by omega)

theorem banned_poly : ComputableInPolyTime (fun p : Store × List Request => banned p.1 p.2)
    (encPair Q Ws) T := by
  let f := fst (encPair Q Ws) W
  let r := snd (encPair Q Ws) W
  have test : ComputableInPolyTime
      (fun p : (Store × List Request) × Request => recalled p.1.1 p.2.2) (encPair (encPair Q Ws) W) B :=
    recalled_poly.comp (f.fst'.prod r.snd')
  have screened := filterWithInput (test := fun (p : Store × List Request) (r : Request) => recalled p.1 r.2)
    (snd Q Ws) test
  exact (map (fst E G)).comp screened

theorem apply_bans_poly : ComputableInPolyTime (fun p : State × Relation => applyBans p.1 p.2) (encPair S T) S := by
  let arg := encPair S T
  let f := fst arg E
  let e := snd arg E
  have screened := filterWithInput (test := fun (p : State × Relation) e => MatchingPairFeedback.keep p.2 e)
    (fst S T).snd' (MatchingPairFeedback.keep_poly.comp (f.snd'.prod e))
  exact (fst S T).fst'.prod screened

attribute [local irreducible] requests catalogue harvest banned applyBans in
theorem advance_poly : ComputableInPolyTime advance F F := by
  let data := encPair F Ws
  let a := fst F Ws
  let rs := snd F Ws
  have keys := catalogue_poly.comp rs
  have cached := harvest_poly.comp ((a.fst'.snd'.prod a.snd').prod keys)
  let later := encPair data Q
  let old := fst data Q
  let fresh := snd data Q
  have learned := banned_poly.comp (fresh.prod old.snd')
  have update := apply_bans_poly.comp (old.fst'.fst'.prod learned)
  exact (update.prod fresh).comp ((id'.prod cached).comp (id'.prod (requests_poly.comp (fst S Q))))

theorem advance_state_bits (f : Frame) : (S (advance f).1).length ≤ (S f.1).length := by
  have h : (T (advance f).1.2).length ≤ (T f.1.2).length :=
    length_encList_sublist E (advance_rel_sublist f)
  rw [length_encPair,length_encPair]
  change 2 * (G f.1.1).length + 1 + (T (advance f).1.2).length ≤
    2 * (G f.1.1).length + 1 + (T f.1.2).length
  omega

theorem advance_store_bits (f : Frame) : (Q (advance f).2).length ≤
    (Q f.2).length + (Q (catalogue (requests f.1))).length := harvest_bits ..

theorem sweep_poly : ComputableInPolyTime sweep S F := by
  let count := (length_list E).comp (snd G T)
  let initial : ComputableInPolyTime (fun s : State => (s,([] : Store))) S F := id'.prod (const [])
  obtain ⟨c,d,bound⟩ := (catalogue_poly.comp requests_poly).polyBounded_length.exists_le
  let budget (s : State) := c * ((S s).length + 1)^d
  have polyBudget : PolyBounded (fun s : State => (S s).length) budget :=
    PolyBounded.of_forall_le c d (fun _ => le_rfl)
  let invariants (s : State) (i : Nat) (f : Frame) :=
    (S f.1).length ≤ (S s).length ∧ (Q f.2).length ≤ (Q ([] : Store)).length + i * budget s
  have polyWhole : PolyBounded (fun s : State => (S s).length)
      (fun s => 2 * (S s).length + (1 + (Q ([] : Store)).length) + s.2.length * budget s) :=
    (((PolyBounded.const 2).mul PolyBounded.self).add (.const (1 + (Q ([] : Store)).length))).add
      (count.polyBounded.mul polyBudget)
  refine (iterate_spec count initial advance_poly invariants (fun _ => ⟨le_rfl,by simp⟩)
    ?_ polyWhole ?_).1
  · intro s i f _ ih
    have oldState : (S (advance f).1).length ≤ (S s).length := (advance_state_bits f).trans ih.1
    have newQueries : (Q (catalogue (requests f.1))).length ≤ budget s :=
      (bound f.1).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right ih.1 1) d))
    have storeBound := advance_store_bits f
    refine ⟨oldState,?_⟩
    have prev := ih.2
    change (Q (advance f).2).length ≤ (Q ([] : Store)).length + (i + 1) * budget s
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · intro s i f occurs inv
    have within : i ≤ s.2.length := occurs
    have lower := Nat.mul_le_mul_right (budget s) within
    rw [length_encPair]
    have smallState := inv.1
    have smallStore := inv.2
    omega

attribute [local irreducible] sweep MatchingRelaxation.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  have solved := MatchingRelaxation.follow_poly.comp (snd S S)
  have fallback := MatchingRelaxation.follow_poly.comp (fst S S)
  have result := optionElimWithInput (body := fun (_ : State × State) b => some b)
    solved fallback ((optionSome B).comp (snd k B))
  apply (result.comp (id'.prod sweep_poly.fst')).of_enc_eq
  intro s
  cases h : MatchingRelaxation.follow (sweep s).1 <;> simp [follow,h]

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRefutationStore
