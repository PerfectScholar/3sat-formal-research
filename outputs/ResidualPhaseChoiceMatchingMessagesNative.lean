import ResidualPhaseChoiceMatchingMessages
import ResidualPhaseChoiceMatchingComponentsNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingMessages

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
private abbrev N := encList encNat
private abbrev K := encPair D N
private abbrev O := encOption B
private abbrev A := encPair L O
private abbrev AS := encList A
private abbrev H := encPair G O
private abbrev HS := encList H
private abbrev P := encPair K AS
private abbrev J := encPair S K

set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private theorem dropRow_poly :
    ComputableInPolyTime (fun p : State × Domain => MatchingComponents.dropRow p.1 p.2) (encPair S D) S :=
  (others_poly.comp ((fst S D).fst'.prod (snd S D))).prod (fst S D).snd'

theorem region_poly : ComputableInPolyTime (fun p : State × Key => region p.1 p.2) J S := by
  let s := fst S K
  let q := snd S K
  exact MatchingComponents.piece_poly.comp ((dropRow_poly.comp (s.prod q.fst')).prod q.snd')

theorem query_poly :
    ComputableInPolyTime (fun p : (State × Key) × Lit => query p.1.1 p.1.2 p.2) (encPair J L) G := by
  let f := fst J L
  let a := snd J L
  let filled := MatchingPivot.pin_poly.comp (f.fst'.prod (f.snd'.fst'.prod a))
  exact (MatchingComponents.piece_poly.comp (filled.prod f.snd'.snd')).fst'

theorem catalogue_poly :
    ComputableInPolyTime (fun p : State × Key => catalogue p.1 p.2) J (encList G) := by
  have queries := mapWithInput (f := fun (p : State × Key) x => query p.1 p.2 x) (snd S K).fst'.fst' query_poly
  exact (AutarkyProfile.dedup_poly G).comp queries

theorem cache_poly : ComputableInPolyTime (fun p : State × Key => cache p.1 p.2) J HS := by
  let data := encPair (encList G) T
  let fields := fst data G
  let ds := snd data G
  let answer := MatchingPivot.attempt_poly.comp (ds.prod fields.snd')
  have evaluate := mapWithInput (f := fun (p : List Query × Relation) ds => (ds,MatchingPivot.attempt (ds,p.2)))
    (fst (encList G) T) (ds.prod answer)
  exact evaluate.comp (catalogue_poly.prod region_poly.snd')

theorem read_poly : ComputableInPolyTime (fun p : Cache × Query => read p.1 p.2) (encPair HS G) O := by
  let k := encPair HS G
  let f := fst k H
  let e := snd k H
  have found := findWithInput (test := fun (p : Cache × Query) e => e.1 == p.2)
    (fst HS G) (beq e.fst' f.snd')
  have run := optionElimWithInput (body := fun (_ : Cache × Query) e => e.2)
    found (const none) (snd k H).snd'
  exact run.of_enc_eq (fun p => by cases h : p.1.find? (fun e => e.1 == p.2) <;> simp [read,h])

attribute [local irreducible] cache query read in
theorem answers_poly : ComputableInPolyTime (fun p : State × Key => answers p.1 p.2) J AS := by
  let k := encPair J HS
  let f := fst k L
  let x := snd k L
  let ds := query_poly.comp (f.fst'.prod x)
  let result := read_poly.comp (f.snd'.prod ds)
  have all := mapWithInput (f := fun (p : (State × Key) × Cache) x => (x,read p.2 (query p.1.1 p.1.2 x)))
    (fst J HS).snd'.fst'.fst' (x.prod result)
  unfold answers
  exact all.comp (id'.prod cache_poly)

theorem keys_poly : ComputableInPolyTime keys S (encList K) := by
  let arg := encPair S D
  let groups := MatchingComponents.components_poly.comp dropRow_poly
  have tagged := mapWithInput (f := fun (p : State × Domain) ns => (p.2,ns))
    groups ((fst arg N).snd'.prod (snd arg N))
  exact flatMapWithInput (fst G T) tagged

theorem ready_poly : ComputableInPolyTime (fun p : State × Packet => ready p.1 p.2) (encPair S P) B := by
  let k := encPair S P
  let q := snd S P
  have isEmpty : ComputableInPolyTime (fun p : State => p.1.isEmpty) S B := by fun_prop
  let nonempty := bool_not.comp (isEmpty.comp (region_poly.comp ((fst S P).prod q.fst')))
  let bit := (snd k A).snd'
  have hasAnswer : ComputableInPolyTime (fun p : (State × Packet) × Answer => p.2.2.isSome) (encPair k A) B := by
    have option := optionElimWithInput (body := fun (_ : (State × Packet) × Answer) (_ : Bool) => true)
      bit (const (encOut := B) false) (const true)
    exact option.of_enc_eq (fun p => by cases p.2.2 <;> rfl)
  have all := allWithInput (test := fun (_ : State × Packet) a => a.2.isSome) q.snd' hasAnswer
  exact bool_and' nonempty all

theorem choose_poly : ComputableInPolyTime choose S (encOption P) := by
  let item := snd S K
  have packets := mapWithInput (f := fun (s : State) q => (q,answers s q)) keys_poly (item.prod answers_poly)
  exact findWithInput packets ready_poly

private theorem inside_poly :
    ComputableInPolyTime (fun p : Key × Domain => inside p.1 p.2) (encPair K D) B := by
  let q := fst K D
  let d := (snd K D).snd'
  exact bool_and' (bne d q.fst'.snd') (contains q.snd' (unary_to_binary.comp d))

private theorem trim_poly : ComputableInPolyTime (fun p : Packet × Domain => trim p.1 p.2) (encPair P D) D := by
  let k := encPair P D
  let f := fst k L
  let x := snd k L
  let d := snd P D
  have lits := filterWithInput (test := fun (p : Packet × Domain) x => p.1.2.contains (x,some true))
    d.fst' (contains f.fst'.snd' (x.prod (const (encOut := O) (some true))))
  exact (beq d.snd' (fst P D).fst'.fst'.snd').ite (lits.prod d.snd') d

theorem erase_poly : ComputableInPolyTime (fun p : State × Packet => erase p.1 p.2) (encPair S P) S := by
  let k := encPair S P
  let f := fst k D
  let d := snd k D
  have survives := bool_not.comp (inside_poly.comp (f.snd'.fst'.prod d))
  have rest := filterWithInput (test := fun (p : State × Packet) d => !inside p.2.1 d) (fst S P).fst' survives
  have ds := mapWithInput (f := fun (p : State × Packet) d => trim p.2 d)
    rest (trim_poly.comp (f.snd'.prod d))
  exact ds.prod (fst S P).snd'

theorem erase_bits (s : State) (p : Packet) : (S (erase s p)).length ≤ (S s).length := by
  have item (d : Domain) : (D (trim p d)).length ≤ (D d).length := by
    have small : (R (trim p d).1).length ≤ (R d.1).length := length_encList_sublist L (trim_sublist p d)
    rw [length_encPair,length_encPair,trim_id]
    omega
  have rows : (G (erase s p).1).length ≤ (G s.1).length :=
    (length_encList_map_le D D (fun d _ => item d)).trans (length_encList_sublist D List.filter_sublist)
  rw [length_encPair,length_encPair]
  change 2 * (G (erase s p).1).length + 1 + (T s.2).length ≤ _
  omega

theorem advance_poly : ComputableInPolyTime advance S S :=
  emptyDomain_poly.ite id' (optionElimWithInput (body := erase) choose_poly id' erase_poly)

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  unfold advance
  split
  · exact le_rfl
  · cases h : choose s
    · exact le_rfl
    · exact erase_bits ..

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

attribute [local irreducible] sweep MatchingComponents.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  let l := fst S S
  let r := snd S S
  have solved := (MatchingComponents.follow_poly.comp r)
  have fallback := MatchingComponents.follow_poly.comp l
  have output := optionElimWithInput (body := fun (_ : State × State) b => some b)
    solved fallback ((optionSome B).comp (snd k B))
  have work := (emptyDomain_poly.comp r).ite (const (some true)) output
  apply (work.comp (id'.prod sweep_poly)).of_enc_eq
  intro s
  cases h : MatchingComponents.follow (sweep s) <;> simp [follow,h]

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingMessages
