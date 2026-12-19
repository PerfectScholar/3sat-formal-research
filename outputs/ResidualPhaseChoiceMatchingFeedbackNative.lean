import ResidualPhaseChoiceMatchingFeedback
import ResidualPhaseChoiceMatchingMessagesNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open MatchingMessages (Packet Answer)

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
private abbrev P := encPair K AS

set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

theorem marked_poly : ComputableInPolyTime (fun p : Packet × Lit => marked p.1 p.2) (encPair P L) B :=
  contains (fst P L).snd' ((snd P L).prod (const (encOut := O) (some false)))

theorem removes_poly : ComputableInPolyTime removes P B :=
  anyWithInput (test := marked) ((fst K AS).fst'.fst') marked_poly

theorem useful_poly : ComputableInPolyTime (fun p : State × Packet => useful p.1 p.2) (encPair S P) B :=
  bool_or' MatchingMessages.ready_poly (removes_poly.comp (snd S P))

theorem choose_poly : ComputableInPolyTime choose S (encOption P) := by
  let item := snd S K
  have packets := mapWithInput (f := fun (s : State) q => (q,MatchingMessages.answers s q))
    MatchingMessages.keys_poly (item.prod MatchingMessages.answers_poly)
  exact findWithInput packets useful_poly

theorem prune_row_poly : ComputableInPolyTime (fun p : Packet × Domain => pruneRow p.1 p.2) (encPair P D) D := by
  let k := encPair P D
  let f := fst k L
  let x := snd k L
  let d := snd P D
  have reject := marked_poly.comp (f.fst'.prod x)
  have lits := filterWithInput (test := fun (p : Packet × Domain) x => !marked p.1 x) d.fst' (bool_not.comp reject)
  exact (beq d.snd' (fst P D).fst'.fst'.snd').ite (lits.prod d.snd') d

theorem prune_poly : ComputableInPolyTime (fun p : State × Packet => prune p.1 p.2) (encPair S P) S := by
  let k := encPair S P
  let f := fst k D
  let d := snd k D
  have ds := mapWithInput (f := fun (p : State × Packet) d => pruneRow p.2 d)
    (fst S P).fst' (prune_row_poly.comp (f.snd'.prod d))
  exact ds.prod (fst S P).snd'

theorem prune_bits (s : State) (p : Packet) : (S (prune s p)).length ≤ (S s).length := by
  have item (d : Domain) : (D (pruneRow p d)).length ≤ (D d).length := by
    have small : (R (pruneRow p d).1).length ≤ (R d.1).length :=
      length_encList_sublist L (prune_row_sublist p d)
    rw [length_encPair,length_encPair,prune_row_id]
    omega
  have rows : (G (prune s p).1).length ≤ (G s.1).length :=
    length_encList_map_le D D (fun d _ => item d)
  rw [length_encPair,length_encPair]
  change 2 * (G (prune s p).1).length + 1 + (T s.2).length ≤ _
  omega

theorem reduce_poly : ComputableInPolyTime (fun p : State × Packet => reduce p.1 p.2) (encPair S P) S :=
  MatchingMessages.ready_poly.ite MatchingMessages.erase_poly prune_poly

theorem advance_poly : ComputableInPolyTime advance S S :=
  emptyDomain_poly.ite id' (optionElimWithInput (body := reduce) choose_poly id' reduce_poly)

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  unfold advance
  split
  · exact le_rfl
  · cases h : choose s with
    | none => exact le_rfl
    | some p =>
      change (S (reduce s p)).length ≤ (S s).length
      unfold reduce
      split
      · exact MatchingMessages.erase_bits s p
      · exact prune_bits s p

theorem rank_poly : ComputableInPolyTime rank S encUnary :=
  unary_add' ((length_list D).comp (fst G T)) ((length_list V).comp (options_poly.comp (fst G T)))

theorem sweep_poly : ComputableInPolyTime sweep S S :=
  (iterate_spec rank_poly id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

attribute [local irreducible] sweep MatchingMessages.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  let l := fst S S
  let r := snd S S
  have solved := MatchingMessages.follow_poly.comp r
  have fallback := MatchingMessages.follow_poly.comp l
  have output := optionElimWithInput (body := fun (_ : State × State) b => some b)
    solved fallback ((optionSome B).comp (snd k B))
  have work := (emptyDomain_poly.comp r).ite (const (some true)) output
  apply (work.comp (id'.prod sweep_poly)).of_enc_eq
  intro s
  cases h : MatchingMessages.follow (sweep s) <;> simp [follow,h]

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingFeedback
