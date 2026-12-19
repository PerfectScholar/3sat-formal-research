import ResidualSignedChoiceReuse

namespace CanonicalResidual.SignedChoice

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched matched_poly)

set_option maxHeartbeats 950000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encList N
private abbrev A := encPair C R
private abbrev RR := encList R

private theorem names_poly : ComputableInPolyTime names R K := map (fst N B)

private theorem served_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => served p.1 p.2)
    (encPair R R) B := by
  let ctx := encPair R R
  exact anyWithInput (test := fun (p : Pins × Clause Nat) l => p.2.contains l) (fst R R)
    (contains (fst ctx L).snd' (snd ctx L))

private theorem pending_poly : ComputableInPolyTime (fun p : CNF Nat × Pins => pending p.1 p.2) A C := by
  let p := fst A R
  let row := snd A R
  have test := bool_not.comp (served_poly.comp (p.snd'.prod row))
  exact filterWithInput (test := fun (q : CNF Nat × Pins) r => !served q.2 r) (fst C R) test

private theorem visible_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => visible p.1 p.2)
    (encPair R R) R := by
  let ctx := encPair R R
  let p := fst ctx L
  let v := (snd ctx L).fst'
  have test : ComputableInPolyTime (fun x : (Pins × Clause Nat) × Literal Nat => !(names x.1.1).contains x.2.1)
      (encPair ctx L) B := bool_not.comp (contains (names_poly.comp p.fst') v)
  exact filterWithInput (test := fun (p : Pins × Clause Nat) l => !(names p.1).contains l.1)
    (snd R R) test

theorem residual_poly : ComputableInPolyTime (fun p : CNF Nat × Pins => residual p.1 p.2) A C := by
  let p := fst A R
  let row := snd A R
  exact mapWithInput (f := fun (q : CNF Nat × Pins) r => visible q.2 r) pending_poly
    (visible_poly.comp (p.snd'.prod row))

attribute [local irreducible] names matched residual in
theorem verifies_poly : ComputableInPolyTime (fun p : CNF Nat × Pins => verifies p.1 p.2) A B := by
  have sizes := names_poly.comp (snd C R)
  have original := (length_list N).comp sizes
  have deduped := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp sizes)
  exact (bool_and' (beq deduped original) (matched_poly.comp residual_poly)).of_enc_eq
    (fun _ => by unfold verifies; rfl)

private theorem unused_poly : ComputableInPolyTime (fun p : Pins × Literal Nat => unused p.2 p.1)
    (encPair R L) R := by
  let ctx := encPair R L
  let chosen := (fst ctx L).snd'.fst'
  let other := (snd ctx L).fst'
  have test : ComputableInPolyTime (fun p : (Pins × Literal Nat) × Literal Nat => p.2.1 != p.1.2.1)
      (encPair ctx L) B := bool_not.comp (beq other chosen)
  exact filterWithInput (test := fun (p : Pins × Literal Nat) l => l.1 != p.2.1) (fst R L) test

theorem plans_poly (k : Nat) : ComputableInPolyTime (plans k) R RR := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let data := encPair R L
    let head := (fst data R).snd'
    let rest := snd data R
    have tails := ih.comp unused_poly
    have prefixed : ComputableInPolyTime
        (fun p : Pins × Literal Nat => (plans k (unused p.2 p.1)).map (p.2 :: ·)) data RR :=
      mapWithInput (f := fun (p : Pins × Literal Nat) row => p.2 :: row) tails (cons' head rest)
    exact cons' (const []) (flatMapWithInput (f := fun (ls : Pins) l =>
      (plans k (unused l ls)).map (l :: ·)) id' prefixed)

attribute [local irreducible] verifies plans in
theorem solveWithin_poly (k : Nat) : ComputableInPolyTime (solveWithin k) C B := by
  have vocab := (AutarkyProfile.dedup_poly L).comp (flatten L)
  have all := (plans_poly k).comp vocab
  exact (anyWithInput (test := fun (f : CNF Nat) ls => verifies f ls) all verifies_poly).of_enc_eq
    (fun _ => by unfold solveWithin; rfl)

end CanonicalResidual.SignedChoice
