import ResidualScopeGuardResolutionChains
import ResidualScopeGuardMatchingTwoChainsNative
import ResidualPhaseNarrowAffineNative
import ResidualConsequenceClosureNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardResolutionChains

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (signedNames shortWords_poly)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair C C
private abbrev O := encOption B

theorem prepare_poly : ComputableInPolyTime prepare C Q := by
  have fromName (bit : Bool) : ComputableInPolyTime (fun p : List Nat × Nat => (p.2,bit))
      (encPair V N) L := (snd V N).prod (const bit)
  have signed : ComputableInPolyTime signedNames V R :=
    flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
      (cons' (fromName false) (cons' (fromName true) (const [])))
  exact id'.prod ((shortWords_poly L 3).comp (signed.comp (CNF.computableInPolyTime_distinctVars N)))

theorem step_poly : ComputableInPolyTime (fun p : Query × CNF Nat => step p.1 p.2) (encPair Q C) C := by
  let source := (fst Q C).fst'
  let candidates := (fst Q C).snd'
  let prior := snd Q C
  have derived := ProjectionWidth.NarrowAffine.narrow_poly.comp (listAppend' source prior)
  have available := listAppend' prior derived
  have keep : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2.filter p.1.contains) Q C :=
    filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.1.contains r) (snd C C)
      (contains (fst Q R).fst' (snd Q R))
  exact keep.comp (available.prod candidates)

theorem close_poly : ComputableInPolyTime close Q C := by
  have fuel := (length_list R).comp (snd C C)
  have lengthBound : PolyBounded (fun p : Query => (Q p).length) (fun p => (C p.2).length) :=
    (snd C C).polyBounded_length
  have stepBound (p : Query) (old : CNF Nat) :
      (C (step p old)).length ≤ (C old).length + (C p.2).length :=
    (length_encList_sublist R (step_sublist p old)).trans (Nat.le_add_left _ _)
  have code := iterateWith_of_bounded_growth (step := step) id' fuel (const ([] : CNF Nat))
    step_poly lengthBound stepBound
  exact code.of_enc_eq (fun p => by simp [close,settle_eq])

theorem strengthen_poly : ComputableInPolyTime strengthen C C := by
  have short : ComputableInPolyTime GuardFactor.short R B := unary_le' (length_list L) (const 2)
  exact listAppend' id' ((filter short).comp (close_poly.comp prepare_poly))

theorem solve_poly : ComputableInPolyTime solve C O := GuardMatchingTwoChains.solve_poly.comp strengthen_poly

end CanonicalResidual.PinSummary.ExteriorScope.GuardResolutionChains
