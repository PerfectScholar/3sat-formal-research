import ResidualSeedAutarkyCompactRailAlias
import ResidualSeedAutarkyCompactPairedScanNative
import ResidualHornPairSaturationNative

namespace CanonicalResidual.SeedAutarky.Compact.RailAlias

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open AutarkyWidth (rail rail_poly)

set_option maxRecDepth 15500
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] readBinary equalRails testPair related choose pairRows moves rename changed quotient reduced

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Ns := encList N
private abbrev O := GuardImplicationTable.encOracle
private abbrev I := encPair N B
private abbrev A := encPair O (encPair N N)
private abbrev AB := encPair A B
abbrev encMoves := encList (encPair N N)

theorem readBinary_poly : ComputableInPolyTime readBinary C O := by
  have light : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 2)) R B :=
    unary_le' (length_list L) (const 2)
  unfold readBinary ImplicationCover.base
  exact GuardImplicationTable.build_poly.comp (filter light)

theorem equalRails_poly : ComputableInPolyTime
    (fun p : Oracle × (Nat × Nat) => equalRails p.1 p.2.1 p.2.2) A B := by
  let orc := fst O (encPair N N)
  let names := snd O (encPair N N)
  let pos := const (encIn := A) (encOut := B) true
  let lhs := names.fst'.prod pos
  let rhs := names.snd'.prod pos
  unfold equalRails
  exact bool_and'
    (GuardImplicationTable.precedes_poly.comp (orc.prod (lhs.prod rhs)))
    (GuardImplicationTable.precedes_poly.comp (orc.prod (rhs.prod lhs)))

private theorem testPair_poly : ComputableInPolyTime
    (fun p : (Oracle × (Nat × Nat)) × Bool => testPair p.1.1 p.1.2.1 p.1.2.2 p.2) AB B := by
  let input := fst A B
  let names := input.snd'
  let flip := snd A B
  let polarity (s : Bool) := const (encIn := AB) (encOut := B) s
  have one (s : Bool) :=
    let here := rail_poly.comp (names.fst'.prod (polarity s))
    let there := rail_poly.comp (names.snd'.prod (bool_xor.comp ((polarity s).prod flip)))
    equalRails_poly.comp (input.fst'.prod (here.prod there))
  unfold testPair
  exact bool_and' (one true) (one false)

private theorem related_poly : ComputableInPolyTime
    (fun p : Oracle × (Nat × Nat) => related p.1 p.2.1 p.2.2) A B := by
  let arg (b : Bool) := (id' (encIn := A)).prod (const (encOut := B) b)
  unfold related
  exact bool_or' (testPair_poly.comp (arg false)) (testPair_poly.comp (arg true))

private theorem choose_poly : ComputableInPolyTime
    (fun p : (Oracle × List Nat) × Nat => choose p.1.1 p.1.2 p.2) (encPair (encPair O Ns) N) I := by
  let ins := encPair (encPair O Ns) N
  let ctx := fst ins N
  let v := snd ins N
  let pair := ctx.snd'.prod v
  let args := ctx.fst'.fst'.prod pair
  have seek := findWithInput (test := fun (p : (Oracle × List Nat) × Nat) w => related p.1.1 p.2 w)
    (fst (encPair O Ns) N).snd' (related_poly.comp args)
  have res := v.prod (bool_not.comp (testPair_poly.comp (args.prod (const (encOut := B) false))))
  let stand := (snd (encPair O Ns) N).prod (const (encOut := B) false)
  refine (optionElimWithInput (body := fun (p : (Oracle × List Nat) × Nat) w =>
    (w,!(testPair p.1.1 p.2 w false))) seek stand res).of_enc_eq ?_
  intro p
  cases h : p.1.2.find? (related p.1.1 p.2) <;> simp [choose,h]

private theorem pairRows_poly : ComputableInPolyTime (fun p : Nat × Image => pairRows p.1 p.2)
    (encPair N I) encMoves := by
  let source := fst N I
  let rep := snd N I
  have row (b : Bool) :=
    let sign := const (encIn := encPair N I) (encOut := B) b
    let here := rail_poly.comp (source.prod sign)
    let there := rail_poly.comp (rep.fst'.prod (bool_xor.comp (sign.prod rep.snd')))
    here.prod there
  unfold pairRows
  exact cons' (row true) (cons' (row false) (const []))

theorem moves_poly : ComputableInPolyTime (fun p : List Nat × CNF Nat => moves p.1 p.2)
    (encPair Ns C) encMoves := by
  let ctx := encPair O Ns
  let arg := encPair ctx N
  let name := snd ctx N
  let pre := (readBinary_poly.comp (snd Ns C)).prod (fst Ns C)
  have pick := pairRows_poly.comp (name.prod choose_poly)
  unfold moves
  exact (flatMapWithInput (f := fun (p : Oracle × List Nat) v => pairRows v (choose p.1 p.2 v))
    (snd O Ns) pick).comp pre

theorem rename_poly : ComputableInPolyTime (fun p : Moves × Nat => rename p.1 p.2)
    (encPair encMoves N) N := by
  let row := encPair N N
  let input := encPair encMoves N
  let name := fst input row
  let edge := snd input row
  have seek := findWithInput (test := fun (p : Moves × Nat) k => k.1 == p.2)
    (fst encMoves N) (beq edge.fst' name.snd')
  refine (optionElimWithInput (body := fun (_ : Moves × Nat) k => k.2)
    seek (snd encMoves N) edge.snd').of_enc_eq ?_
  intro p
  cases h : p.1.find? (fun k => k.1 == p.2) <;> simp [rename,h]

theorem changed_poly : ComputableInPolyTime changed encMoves B := by
  let row := encPair N N
  let e := snd encMoves row
  unfold changed
  exact anyWithInput (test := fun (_ : Moves) p => !(p.1 == p.2)) id'
    (bool_not.comp (beq e.fst' e.snd'))

private theorem relabel_poly : ComputableInPolyTime (fun p : CNF Nat × Moves => p.1.relabel (rename p.2))
    (encPair C encMoves) C := by
  let i := encPair C encMoves
  let rr := encPair i R
  let lit := snd rr L
  let rs := (fst rr L).fst'.snd'
  have each := (rename_poly.comp (rs.prod lit.fst')).prod lit.snd'
  have row := mapWithInput (f := fun (p : (CNF Nat × Moves) × Clause Nat) (l : Literal Nat) =>
    (rename p.1.2 l.1,l.2)) (snd i R) each
  exact mapWithInput (f := fun (p : CNF Nat × Moves) r => r.relabel (rename p.2)) (fst C encMoves) row

private theorem tautology_poly : ComputableInPolyTime SignedPropagationSubstitution.tautology R B := by
  let l := snd R L
  let flip := l.fst'.prod (bool_not.comp l.snd')
  exact anyWithInput (test := fun (r : Clause Nat) l => r.contains (l.1,!l.2)) id'
    (contains (fst R L) flip)

theorem quotient_poly : ComputableInPolyTime (fun p : CNF Nat × Moves => quotient p.1 p.2)
    (encPair C encMoves) C := by
  have trim : ComputableInPolyTime (List.filter (fun r => !SignedPropagationSubstitution.tautology r)) C C :=
    filter (bool_not.comp tautology_poly)
  unfold quotient
  exact AutarkyProfile.uniqueRows_poly.comp (trim.comp (HornPair.clean_poly.comp relabel_poly))

theorem reduced_poly : ComputableInPolyTime (fun p : CNF Nat × Moves => reduced p.1 p.2)
    (encPair C encMoves) C := by
  unfold reduced
  exact ClauseMinimum.normalize_poly.comp quotient_poly

#print axioms moves_poly
#print axioms rename_poly
#print axioms quotient_poly
#print axioms reduced_poly

end CanonicalResidual.SeedAutarky.Compact.RailAlias
