import ResidualProbeSharedSeedPairCoverRookRenumber
import ResidualProbeSharedSeedPairCoverRookAssignNative
import ResidualProbeSharedSeedPairCoverCliqueRungEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev C := encPair N E
private abbrev L := encList C
private abbrev W := encPair (encPair Es Es) N

set_option maxHeartbeats 1500000

theorem rank_poly : ComputableInPolyTime (fun p : List Nat × Nat => rank p.1 p.2) (encPair Ns N) N := by
  let input := encPair Ns N
  let req := fst input U
  let atIndex := snd input U
  let size := (length_list N).comp (fst Ns N)
  have key := listGetDWithInput req.fst' atIndex 0
  have first := findWithInput (test := fun (p : List Nat × Nat) i => p.1.getD i 0 == p.2)
    (unary_range' size) (beq key req.snd')
  exact unary_to_binary.comp (optionGetDWithInput first size)

theorem dense_poly : ComputableInPolyTime dense L L := by
  let ctx := fst L C
  let cell := snd L C
  have rows := (map (snd N E).fst').comp ctx
  have cols := (map (snd N E).snd').comp ctx
  have newRow := rank_poly.comp (rows.prod cell.snd'.fst')
  have newCol := rank_poly.comp (cols.prod cell.snd'.snd')
  exact mapWithInput (f := denseCell) id' (cell.fst'.prod (newRow.prod newCol))

def solve (q : WeightedQuery) (cs : Layout) : Option Bool := decideDense q (dense cs)

theorem solve_exact {q : WeightedQuery} {cs : Layout} {b : Bool}
    (h : solve q cs = some b) : b = true ↔ weightedWithin q :=
  decideDense_exact h

theorem solve_available {q : WeightedQuery} {cs : Layout} (fitting : FitsLayout q.1.1 cs) :
    (solve q cs).isSome = true := by
  simp [solve,decideDense,dense_check fitting]

theorem solve_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Layout => solve p.1 p.2)
      (encPair W L) (encOption B) :=
  decideDense_poly.comp ((fst W L).prod (dense_poly.comp (snd W L)))

def portfolioWith (k cap width : Nat) (q : WeightedQuery) (cs : Layout) : Option Bool :=
  (solve q cs).orElse (fun _ => CliqueRungs.portfolio k cap width q)

theorem portfolioWith_exact {k cap width : Nat} {q : WeightedQuery} {cs : Layout} {b : Bool}
    (answer : portfolioWith k cap width q cs = some b) : b = true ↔ weightedWithin q := by
  cases h : solve q cs with
  | none => exact CliqueRungs.portfolio_exact (by simpa [portfolioWith,h] using answer)
  | some a =>
    have equal : a = b := by simpa [portfolioWith,h] using answer
    exact solve_exact (equal ▸ h)

theorem portfolioWith_preserves {k cap width : Nat} {q : WeightedQuery} {cs : Layout} {b : Bool}
    (old : CliqueRungs.portfolio k cap width q = some b) : portfolioWith k cap width q cs = some b := by
  cases new : solve q cs with
  | none => simpa [portfolioWith,new] using old
  | some a =>
    have equal := Bool.eq_iff_iff.mpr ((solve_exact new).trans (CliqueRungs.portfolio_exact old).symm)
    simp [portfolioWith,new,equal]

attribute [local irreducible] solve CliqueRungs.portfolio

theorem portfolioWith_poly (k cap width : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × Layout => portfolioWith k cap width p.1 p.2)
      (encPair W L) (encOption B) := by
  have lower := (CliqueRungs.portfolio_poly k cap width).comp (fst W L)
  have choose := optionElimWithInput (body := fun (_ : WeightedQuery × Layout) b => some b)
    solve_poly lower ((optionSome B).comp (snd (encPair W L) B))
  exact choose.of_enc_eq (fun p => by cases h : solve p.1 p.2 <;> simp [portfolioWith,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout
