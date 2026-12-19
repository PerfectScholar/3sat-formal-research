import ResidualReciprocalAutarkyErase

namespace CanonicalResidual.ReciprocalAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardImplicationTable (vertices_poly)

set_option maxHeartbeats 780000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption R
private abbrev Q := encPair C L
private abbrev H := encPair L C
private abbrev E := encPair L O
private abbrev T := encList E

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate : Literal Nat → Literal Nat) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem bad_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => bad p.1 p.2) Q C := by
  let l := (fst Q R).snd'
  let r := snd Q R
  have miss := bool_and' (contains r (negate_poly.comp l)) (bool_not.comp (contains r l))
  exact filterWithInput (test := fun (p : CNF Nat × Literal Nat) r =>
    r.contains p.2.negate && !(r.contains p.2)) (fst C L) miss

private theorem meet_poly : ComputableInPolyTime (fun p : Literal Nat × CNF Nat => meet p.1 p.2) H O := by
  let head := findWithInput (test := fun (_ : Literal Nat × CNF Nat) (_ : Clause Nat) => true)
    (snd L C) (const true)
  have first : ComputableInPolyTime (fun p : Literal Nat × CNF Nat => p.2.head?) H O :=
    head.of_enc_eq (fun p => by cases p.2 <;> rfl)
  let ctx := encPair H R
  let input := encPair ctx L
  let p := fst ctx L
  let q := snd ctx L
  let apart := bool_not.comp (beq q.fst' p.fst'.fst'.fst')
  let shows := contains (snd input R) (fst input R).snd'
  have contained := allWithInput (test := fun (p : ((Literal Nat × CNF Nat) × Clause Nat) × Literal Nat)
      r => r.contains p.2)
    (fst ctx L).fst'.snd' shows
  have chosen := filterWithInput (test := fun (p : (Literal Nat × CNF Nat) × Clause Nat) (q : Literal Nat) =>
      !(q.1 == p.1.1.1) && p.1.2.all (fun r => r.contains q))
    (snd H R) (bool_and' apart contained)
  have compact : ComputableInPolyTime (fun p : (Literal Nat × CNF Nat) × Clause Nat =>
      (p.2.filter (fun q => !(q.1 == p.1.1.1) && p.1.2.all (fun r => r.contains q))).dedup) ctx R :=
    (AutarkyProfile.dedup_poly L).comp chosen
  exact optionMapWithInput first compact

private theorem supports_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => supports p.1 p.2) Q O :=
  meet_poly.comp ((snd C L).prod bad_poly)

theorem table_poly : ComputableInPolyTime table C T :=
  mapWithInput (f := fun (f : CNF Nat) l => (l,supports f l)) vertices_poly ((snd C L).prod supports_poly)

private theorem permits_poly : ComputableInPolyTime (fun p : Entry × Literal Nat => permits p.1 p.2) (encPair E L) B := by
  let input := encPair E L
  let has := contains (snd input R) (fst input R).snd'
  exact optionElimWithInput (body := fun (p : Entry × Literal Nat) qs => qs.contains p.2)
    (fst E L).snd' (const true) has

private theorem reciprocal_poly : ComputableInPolyTime (fun p : List Entry × (Literal Nat × Literal Nat) =>
    reciprocal p.1 p.2.1 p.2.2) (encPair T (encPair L L)) B := by
  let input := encPair T (encPair L L)
  let p := fst input E
  let e := snd input E
  let matchName := beq e.fst' p.snd'.snd'
  let compat := permits_poly.comp (e.prod p.snd'.fst')
  exact anyWithInput (test := fun (p : List Entry × (Literal Nat × Literal Nat)) e =>
    e.1 == p.2.2 && permits e p.2.1) (fst T (encPair L L)) (bool_and' matchName compat)

private theorem enabled_poly : ComputableInPolyTime (fun p : List Entry × Entry => enabled p.1 p.2)
    (encPair T E) B := by
  let input := encPair T E
  let frame := encPair input R
  let p := fst frame L
  let cand := snd frame L
  let args := p.fst'.fst'.prod (p.fst'.snd'.fst'.prod cand)
  let check := reciprocal_poly.comp args
  have calls := anyWithInput (test := fun (p : (List Entry × Entry) × Clause Nat) q =>
    reciprocal p.1.1 p.1.2.1 q) (snd input R) check
  exact optionElimWithInput (body := fun (p : List Entry × Entry) qs => qs.any (reciprocal p.1 p.2.1))
    (snd T E).snd' (const true) calls

theorem domain_poly : ComputableInPolyTime domain C (encList N) := by
  have marks := filterWithInput (test := fun (t : List Entry) e => enabled t e) id' enabled_poly
  let names := map ((fst N B).comp (fst L O))
  exact (AutarkyProfile.dedup_poly N).comp (names.comp (marks.comp table_poly))

attribute [local irreducible] domain in
theorem step_poly : ComputableInPolyTime step C C := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,domain f)) C (encPair C (encList N)) :=
    (id' (encIn := C)).prod domain_poly
  exact (UniformAutarky.erase_poly.comp input).of_enc_eq (fun _ => rfl)

theorem closure_poly : ComputableInPolyTime closure C C :=
  iterate (length_list R) id' step_poly PolyBounded.self
    (fun f i _ => length_encList_sublist R (rounds_sublist f i))

end CanonicalResidual.ReciprocalAutarky
