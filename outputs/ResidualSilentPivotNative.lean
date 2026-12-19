import ResidualSilentPivot
import ResidualHornPairNative

namespace CanonicalResidual.SilentPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 690000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Q := encPair C N

theorem eraseName_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => eraseName p.1 p.2) (encPair N R) R := by
  let X := encPair N R
  let distinct := bool_not.comp (beq (snd X L).fst' (fst X L).fst')
  exact filterWithInput (snd N R) distinct

private theorem onSide_poly : ComputableInPolyTime (fun p : Literal Nat × Clause Nat => onSide p.1.1 p.1.2 p.2)
    (encPair L R) B := by
  let r := snd L R
  exact bool_and' (contains r (fst L R)) (bool_not.comp (HornPair.tautology_poly.comp r))

theorem fragments_poly (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => fragments p.1 p.2 b) Q C := by
  let p := fst Q R
  let r := snd Q R
  let selected := filterWithInput (test := fun (p : CNF Nat × Nat) r => onSide p.2 b r)
    (fst C N) (onSide_poly.comp ((p.snd'.prod (const b)).prod r))
  exact mapWithInput (f := fun (p : CNF Nat × Nat) r => eraseName p.2 r) selected (eraseName_poly.comp (p.snd'.prod r))

theorem allTautology_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.1.all (fun l => p.2.all (fun r => tautology (l ++ r))))
      (encPair C C) B := by
  let X := encPair C C
  let Y := encPair X R
  let joined := listAppend' (fst Y R).snd' (snd Y R)
  let pair := HornPair.tautology_poly.comp joined
  let right := allWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) r => tautology (p.2 ++ r)) (fst X R).snd' pair
  exact allWithInput (test := fun (p : CNF Nat × CNF Nat) l => p.2.all (fun r => tautology (l ++ r))) (fst C C) right

theorem safe_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => safe p.1 p.2) Q B :=
  allTautology_poly.comp ((fragments_poly true).prod (fragments_poly false))

theorem candidates_poly : ComputableInPolyTime candidates C (encList N) :=
  filterWithInput (test := fun (f : CNF Nat) v => safe f v) (CNF.computableInPolyTime_distinctVars N) safe_poly

attribute [local irreducible] candidates in
theorem step_poly : ComputableInPolyTime step C C :=
  UniformAutarky.erase_poly.comp ((id' (encIn := C)).prod candidates_poly)

theorem closure_poly : ComputableInPolyTime closure C C :=
  iterate (length_list R) id' step_poly PolyBounded.self
    (fun f i _ => length_encList_sublist R (rounds_sublist f i))

end CanonicalResidual.SilentPivot
