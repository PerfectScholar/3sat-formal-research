import ResidualProbeSharedSeedPairCoverSignedInteractionSourceHit

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceHit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FactoredRewrite.Partial.Closure

private abbrev B := encBool
private abbrev L := encPair encNat B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Q := encPair C L
private abbrev O := encOption B

set_option maxHeartbeats 800000

private theorem consistent_poly : ComputableInPolyTime (fun p : Lit × Lit => consistent p.1 p.2)
    (encPair L L) B := by
  let l := fst L L
  let r := snd L L
  exact bool_or' (bool_not.comp (beq l.fst' r.fst')) (beq l.snd' r.snd')

theorem missed_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => missed p.1 p.2) Q C := by
  let input := fst Q R
  let row := snd Q R
  exact filterWithInput (test := fun (p : CNF Nat × Lit) (row : Clause Nat) => !row.contains p.2)
    (fst C L) (bool_not.comp (contains row input.snd'))

theorem accepts_right_poly : ComputableInPolyTime (fun p : (CNF Nat × Lit) × Lit =>
    acceptsRight p.1.1 p.1.2 p.2) (encPair Q L) B := by
  let l := (fst Q L).snd'
  let r := snd Q L
  let good := consistent_poly.comp (l.prod r)
  let input := fst (encPair Q L) R
  let row := snd (encPair Q L) R
  have covers : ComputableInPolyTime (fun p : (CNF Nat × Lit) × Lit => p.1.1.all fun row => row.contains p.2)
      (encPair Q L) B :=
    allWithInput (test := fun (p : (CNF Nat × Lit) × Lit) (row : Clause Nat) => row.contains p.2)
      (fst Q L).fst' (contains row input.snd')
  exact bool_and' good covers

private theorem head_poly : ComputableInPolyTime (fun f : CNF Nat => f.headD []) C R := by
  change ComputableInPolyTime (fun f : CNF Nat => f.headD []) (encList R) R
  exact ComputableInPolyTime.headD []

private theorem empty_poly : ComputableInPolyTime (List.isEmpty (α := Clause Nat)) C B :=
  (beq (id' (encIn := C)) (const ([] : CNF Nat))).of_enc_eq (fun f => by cases f <;> rfl)

attribute [local irreducible] acceptsRight missed

theorem accepts_missed_poly :
    ComputableInPolyTime (fun p : CNF Nat × Lit => acceptsMissed p.1 p.2) Q B := by
  let first := head_poly.comp (fst C L)
  have run : ComputableInPolyTime (fun p : CNF Nat × Lit =>
      (p.1.headD []).any fun r => acceptsRight p.1 p.2 r) Q B :=
    anyWithInput (test := fun (p : CNF Nat × Lit) r => acceptsRight p.1 p.2 r) first accepts_right_poly
  exact bool_or' (empty_poly.comp (fst C L)) run

attribute [local irreducible] acceptsMissed

theorem accepts_left_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => acceptsLeft p.1 p.2) Q B :=
  (accepts_missed_poly.comp (missed_poly.prod (snd C L))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] acceptsLeft

theorem detects_poly : ComputableInPolyTime detects C B := by
  have run : ComputableInPolyTime (fun f : CNF Nat => (f.headD []).any (acceptsLeft f)) C B :=
    anyWithInput (test := acceptsLeft) head_poly accepts_left_poly
  exact bool_or' empty_poly run

attribute [local irreducible] ComputableInPolyTime encList encPair detects Boundary.fromSAT in
theorem from_sat_poly (cap : Nat) : ComputableInPolyTime (fromSAT cap) C O :=
  (detects_poly.ite (const (some true)) (Boundary.from_sat_poly cap)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceHit
