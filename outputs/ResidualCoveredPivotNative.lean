import ResidualCoveredPivotClosure
import ResidualSilentPivotNative

namespace CanonicalResidual.CoveredPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 730000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Q := encPair C N

private theorem covers_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => AffineCertificate.covers p.1 p.2)
    (encPair C R) B := by
  let X := encPair C R
  let Y := encPair X R
  let sub := allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) l => p.1.2.contains l)
    (snd X R) (contains (fst Y L).fst'.snd' (snd Y L))
  exact anyWithInput (fst C R) sub

theorem coveredPair_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => coveredPair p.1 p.2) (encPair C R) B :=
  bool_or' (HornPair.tautology_poly.comp (snd C R)) covers_poly

theorem safe_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => safe p.1 p.2) Q B := by
  let X := encPair C (encPair C C)
  let Y := encPair X R
  let joined := listAppend' (fst Y R).snd' (snd Y R)
  let pair := coveredPair_poly.comp ((fst Y R).fst'.fst'.prod joined)
  let right := allWithInput (test := fun (p : (CNF Nat × CNF Nat × CNF Nat) × Clause Nat) r => coveredPair p.1.1 (p.2 ++ r))
    (fst X R).snd'.snd' pair
  let both := allWithInput
    (test := fun (p : CNF Nat × CNF Nat × CNF Nat) l => p.2.2.all fun r => coveredPair p.1 (l ++ r))
    (snd C (encPair C C)).fst' right
  exact both.comp ((fst C N).prod ((SilentPivot.fragments_poly true).prod (SilentPivot.fragments_poly false)))

theorem candidates_poly : ComputableInPolyTime candidates C (encList N) :=
  filterWithInput (test := fun (f : CNF Nat) v => safe f v) (CNF.computableInPolyTime_distinctVars N) safe_poly

attribute [local irreducible] candidates in
theorem step_poly : ComputableInPolyTime step C C :=
  UniformAutarky.erase_poly.comp ((id' (encIn := C)).prod candidates_poly)

theorem closure_poly : ComputableInPolyTime closure C C :=
  iterate (length_list R) id' step_poly PolyBounded.self
    (fun f i _ => length_encList_sublist R (rounds_sublist f i))

end CanonicalResidual.CoveredPivot
