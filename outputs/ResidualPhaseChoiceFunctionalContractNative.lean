import ResidualPhaseChoiceFunctionalContract
import ResidualPhaseChoicePairNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FunctionalContract

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev A := encPair D D
private abbrev P := encPair T A
private abbrev O := encOption encBool

set_option maxHeartbeats 1800000

theorem determined_poly :
    ComputableInPolyTime (fun p : Relation × Arc => determined p.1 p.2.1 p.2.2) P encBool := by
  let u := encPair P L
  let v := encPair u L
  let f := fst v L
  let data := f.fst'.fst'
  let anchor := offer_poly.comp (data.snd'.fst'.prod f.fst'.snd')
  let left := offer_poly.comp (data.snd'.snd'.prod f.snd')
  let right := offer_poly.comp (data.snd'.snd'.prod (snd v L))
  have l := allowed_poly.comp (data.fst'.prod (anchor.prod left))
  have r := allowed_poly.comp (data.fst'.prod (anchor.prod right))
  have inner := allWithInput (test := fun (p : ((Relation × Arc) × Lit) × Lit) c =>
    (p.2 == c) || !(allowed p.1.1.1 (offer p.1.1.2.1 p.1.2) (offer p.1.1.2.2 p.2) &&
      allowed p.1.1.1 (offer p.1.1.2.1 p.1.2) (offer p.1.1.2.2 c)))
    (fst u L).fst'.snd'.snd'.fst' (bool_or' (beq f.snd' (snd v L)) (bool_not.comp (bool_and' l r)))
  have middle := allWithInput (test := fun (p : (Relation × Arc) × Lit) b =>
    p.1.2.2.1.all fun c => (b == c) || !(allowed p.1.1 (offer p.1.2.1 p.2) (offer p.1.2.2 b) &&
      allowed p.1.1 (offer p.1.2.1 p.2) (offer p.1.2.2 c)))
    (fst P L).snd'.snd'.fst' inner
  have outer := allWithInput (test := fun (p : Relation × Arc) a =>
    p.2.2.1.all fun b => p.2.2.1.all fun c =>
      (b == c) || !(allowed p.1 (offer p.2.1 a) (offer p.2.2 b) && allowed p.1 (offer p.2.1 a) (offer p.2.2 c)))
    (snd T A).fst'.fst' middle
  exact bool_and' (bool_not.comp (beq (snd T A).fst'.snd' (snd T A).snd'.snd')) outer

theorem pairs_poly : ComputableInPolyTime pairs G (encList A) := by
  have one := mapWithInput (f := fun (p : List Domain × Domain) r => (p.2,r))
    (fst G D) ((fst (encPair G D) D).snd'.prod (snd (encPair G D) D))
  exact flatMapWithInput id' one

theorem pick_poly : ComputableInPolyTime pick S (encOption A) :=
  findWithInput (pairs_poly.comp (fst G T)) (determined_poly.comp ((fst S A).snd'.prod (snd S A)))

private theorem retain_poly :
    ComputableInPolyTime (fun p : (Relation × Arc) × Domain => retain p.1.1 p.1.2 p.2)
      (encPair P D) D := by
  let f := fst P D
  let d := snd P D
  exact (beq d.snd' f.snd'.fst'.snd').ite (restrict_poly.comp ((f.fst'.prod f.snd'.snd').prod d)) d

theorem keep_poly :
    ComputableInPolyTime (fun p : (Relation × Arc) × Edge => keep p.1.1 p.1.2 p.2)
      (encPair P E) encBool := by
  let f := fst P E
  let e := snd P E
  let id := f.snd'.fst'.snd'
  have incident := bool_or' (beq e.fst'.fst' id) (beq e.snd'.fst' id)
  exact bool_or' (bool_not.comp incident) (joint_poly.comp ((f.fst'.prod f.snd'.snd').prod e))

theorem substitute_poly : ComputableInPolyTime (fun p : State × Arc => substitute p.1 p.2) (encPair S A) S := by
  let w := encPair S A
  let s := fst S A
  let q := snd S A
  let data := s.snd'.prod q
  have rest := others_poly.comp (s.fst'.prod q.snd')
  have rows := mapWithInput (f := fun (p : State × Arc) d => retain p.1.2 p.2 d)
    rest (retain_poly.comp ((data.comp (fst w D)).prod (snd w D)))
  have rel := filterWithInput (test := fun (p : State × Arc) e => keep p.1.2 p.2 e)
    s.snd' (keep_poly.comp ((data.comp (fst w E)).prod (snd w E)))
  exact rows.prod rel

theorem substitute_rows_bits (s : State) (q : Arc) : (G (substitute s q).1).length ≤ (G s.1).length := by
  have smaller (d : Domain) : (D (retain s.2 q d)).length ≤ (D d).length := by
    have short : (R (retain s.2 q d).1).length ≤ (R d.1).length :=
      length_encList_sublist L (retain_sublist s.2 q d)
    rw [length_encPair,length_encPair,retain_id]
    change 2 * (R (retain s.2 q d).1).length + 1 + (encUnary d.2).length ≤ _
    omega
  exact (length_encList_map_le D D (fun d _ => smaller d)).trans (length_encList_sublist D List.filter_sublist)

theorem substitute_bits (s : State) (q : Arc) : (S (substitute s q)).length ≤ (S s).length := by
  have rows := substitute_rows_bits s q
  have edges : (T (substitute s q).2).length ≤ (T s.2).length :=
    length_encList_sublist E List.filter_sublist
  rw [length_encPair,length_encPair]
  omega

theorem advance_poly : ComputableInPolyTime advance S S := by
  have step := optionElimWithInput (body := substitute) pick_poly ChoicePair.advance_poly substitute_poly
  exact emptyDomain_poly.ite id' step

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  unfold advance
  split
  · exact le_rfl
  · cases h : pick s with
    | none => exact ChoicePair.advance_bits s
    | some q => exact substitute_bits s q

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have check := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact check.ite (const (some true)) (decideResidual_poly.comp (sweep_poly.comp start_poly))

end CanonicalResidual.ProjectionWidth.ChoicePair.FunctionalContract
