import ResidualPhaseChoiceTwoSupport
import ResidualPhaseChoiceFunctionalContractNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open FunctionalContract (Arc)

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
private abbrev Q := encPair T A
private abbrev P := encPair Q E
private abbrev B := encBool
private abbrev O := encOption B

set_option maxHeartbeats 1800000

theorem pool_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × Choice => pool p.1.1 p.1.2 p.2)
      (encPair (encPair T D) V) R := by
  let t := encPair (encPair T D) V
  let f := fst t L
  let x := offer_poly.comp (f.fst'.snd'.prod (snd t L))
  have compatible := allowed_poly.comp (f.fst'.fst'.prod (x.prod f.snd'))
  have candidates := filterWithInput (test := fun (p : (Relation × Domain) × Choice) l =>
    allowed p.1.1 (offer p.1.2 l) p.2) (fst (encPair T D) V).snd'.fst' compatible
  exact (AutarkyProfile.dedup_poly L).comp candidates

private theorem fits_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × Edge => fits p.1.1 p.1.2 p.2)
      (encPair (encPair T V) E) B := by
  let f := fst (encPair T V) E
  let e := snd (encPair T V) E
  exact bool_and' (allowed_poly.comp (f.fst'.prod (f.snd'.prod e.fst')))
    (allowed_poly.comp (f.fst'.prod (f.snd'.prod e.snd')))

theorem extends_poly : ComputableInPolyTime (fun p : ((Relation × Domain) × Choice) × Edge =>
    hasExtension p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair (encPair (encPair T D) V) E) B := by
  let i := encPair (encPair T D) V
  let t := encPair i E
  let f := fst t L
  let x := offer_poly.comp (f.fst'.fst'.snd'.prod (snd t L))
  let test := fits_poly.comp ((f.fst'.fst'.fst'.prod x).prod f.snd')
  exact anyWithInput (test := fun (p : ((Relation × Domain) × Choice) × Edge) x =>
    fits p.1.1.1 (offer p.1.1.2 x) p.2) (pool_poly.comp (fst i E)) test

private theorem anchor_fits_poly : ComputableInPolyTime (fun p : ((Relation × Arc) × Edge) × Lit =>
    fits p.1.1.1 (offer p.1.1.2.1 p.2) p.1.2) (encPair P L) B := by
  let f := fst P L
  let a := offer_poly.comp (f.fst'.snd'.fst'.prod (snd P L))
  exact fits_poly.comp ((f.fst'.fst'.prod a).prod f.snd')

private theorem anchor_extends_poly : ComputableInPolyTime (fun p : ((Relation × Arc) × Edge) × Lit =>
    hasExtension p.1.1.1 p.1.1.2.2 (offer p.1.1.2.1 p.2) p.1.2) (encPair P L) B := by
  let f := fst P L
  let a := offer_poly.comp (f.fst'.snd'.fst'.prod (snd P L))
  let r := f.fst'.snd'.snd'
  exact extends_poly.comp (((f.fst'.fst'.prod r).prod a).prod f.snd')

theorem possible_poly : ComputableInPolyTime (fun p : (Relation × Arc) × Edge =>
    possible p.1.1 p.1.2 p.2) P B :=
  anyWithInput (test := fun (p : (Relation × Arc) × Edge) a =>
    fits p.1.1 (offer p.1.2.1 a) p.2 && hasExtension p.1.1 p.1.2.2 (offer p.1.2.1 a) p.2)
    (fst Q E).snd'.fst'.fst' (bool_and' anchor_fits_poly anchor_extends_poly)

private theorem outside_poly : ComputableInPolyTime (fun p : Arc × Choice => outside p.1 p.2)
    (encPair A V) B := by
  let q := fst A V
  let i := (snd A V).fst'
  exact bool_and' (bool_not.comp (beq i q.fst'.snd')) (bool_not.comp (beq i q.snd'.snd'))

private theorem remote_poly : ComputableInPolyTime (fun p : Arc × Edge => remote p.1 p.2)
    (encPair A E) B := by
  let q := fst A E
  let e := snd A E
  have l := outside_poly.comp (q.prod e.fst')
  have r := outside_poly.comp (q.prod e.snd')
  exact bool_and' (bool_and' l r) (bool_not.comp (beq e.fst'.fst' e.snd'.fst'))

private theorem uniform_poly : ComputableInPolyTime (fun p : (Relation × Arc) × Edge =>
    uniform p.1.1 p.1.2 p.2) P B := by
  let remotePair := remote_poly.comp ((fst Q E).snd'.prod (snd Q E))
  have allPairs := allWithInput (test := fun (p : (Relation × Arc) × Edge) a =>
    !fits p.1.1 (offer p.1.2.1 a) p.2 || hasExtension p.1.1 p.1.2.2 (offer p.1.2.1 a) p.2)
    (fst Q E).snd'.fst'.fst' (bool_or' (bool_not.comp anchor_fits_poly) anchor_extends_poly)
  exact bool_or' (bool_not.comp (bool_and' remotePair possible_poly)) allPairs

private theorem living_poly : ComputableInPolyTime (fun p : List Domain × Edge => living p.1 p.2)
    (encPair G E) B := by
  let cs := options_poly.comp (fst G E)
  let e := snd G E
  exact bool_and' (contains cs e.fst') (contains cs e.snd')

theorem eligible_poly : ComputableInPolyTime (fun p : State × Arc => eligible p.1 p.2) (encPair S A) B := by
  let i := encPair S A
  let fields := fst i L
  let a := offer_poly.comp (fields.snd'.fst'.prod (snd i L))
  let supported := pool_poly.comp ((fields.fst'.snd'.prod fields.snd'.snd').prod a)
  let check := unary_le' ((length_list L).comp supported) (const 2)
  let q := snd S A
  let rel := (fst S A).snd'
  have short := allWithInput (test := fun (p : State × Arc) a =>
    decide ((pool p.1.2 p.2.2 (offer p.2.1 a)).length ≤ 2)) q.fst'.fst' check
  let f := fst i E
  let e := snd i E
  let live := living_poly.comp (f.fst'.fst'.prod e)
  let test := uniform_poly.comp ((f.fst'.snd'.prod f.snd').prod e)
  have agreement := allWithInput (test := fun (p : State × Arc) e =>
    !living p.1.1 e || uniform p.1.2 p.2 e) rel (bool_or' (bool_not.comp live) test)
  exact bool_and' (bool_and' (bool_not.comp (beq q.fst'.snd' q.snd'.snd')) short) agreement

theorem pick_poly : ComputableInPolyTime pick S (encOption A) :=
  findWithInput (FunctionalContract.pairs_poly.comp (fst G T))
    eligible_poly

private theorem keep_poly : ComputableInPolyTime (fun p : (Relation × Arc) × Edge =>
    keep p.1.1 p.1.2 p.2) P B :=
  bool_and' FunctionalContract.keep_poly (bool_or'
    (bool_not.comp (remote_poly.comp ((fst Q E).snd'.prod (snd Q E)))) possible_poly)

theorem eliminate_poly : ComputableInPolyTime (fun p : State × Arc => eliminate p.1 p.2) (encPair S A) S := by
  let w := encPair S A
  have rel := filterWithInput (test := fun (p : State × Arc) e => keep p.1.2 p.2 e)
    (fst S A).snd' (keep_poly.comp (((fst w E).fst'.snd'.prod (fst w E).snd').prod (snd w E)))
  exact FunctionalContract.substitute_poly.fst'.prod rel

theorem eliminate_bits (s : State) (q : Arc) : (S (eliminate s q)).length ≤ (S s).length := by
  have ds : (G (eliminate s q).1).length ≤ (G s.1).length :=
    FunctionalContract.substitute_rows_bits s q
  have es : (T (eliminate s q).2).length ≤ (T s.2).length :=
    length_encList_sublist E List.filter_sublist
  rw [length_encPair,length_encPair]
  omega

theorem advance_poly : ComputableInPolyTime advance S S :=
  emptyDomain_poly.ite id' (optionElimWithInput (body := eliminate) pick_poly FunctionalContract.advance_poly eliminate_poly)

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  unfold advance
  split
  · exact le_rfl
  · cases h : pick s with
    | none => exact FunctionalContract.advance_bits s
    | some q => exact eliminate_bits s q

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have check := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact check.ite (const (some true)) (decideResidual_poly.comp (sweep_poly.comp start_poly))

end CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport
