import ResidualAffineBoundaryCoverRaw

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases

set_option maxHeartbeats 1200000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev Q := encPair C V
private abbrev G := encSystem
private abbrev B := encBool
private abbrev U := encPair N N
private abbrev J := encPair Q U
private abbrev F := encPair (encPair C C) (encPair C C)
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem privatePair_poly : ComputableInPolyTime (fun p : List Nat × Ends => privatePair p.1 p.2)
    (encPair V U) B := by
  let ns := fst V U
  let names := snd V U
  exact bool_and' (bool_not.comp (contains ns names.fst')) (bool_not.comp (contains ns names.snd'))

theorem admissible_poly : ComputableInPolyTime (fun p : Input × Ends => admissible p.1 p.2) J B := by
  let input := fst Q U
  let ends := snd Q U
  exact bool_and' (privatePair_poly.comp (input.snd'.prod ends))
    (PairSearch.valid_poly.comp (input.fst'.prod ends))

theorem locate_poly : ComputableInPolyTime locate Q (encOption U) := by
  let first := findWithInput (test := fun (q : Input) p => admissible q p)
    (PairSearch.candidates_poly.comp (fst C V)) admissible_poly
  exact first.comp ((PairSearch.ternary_poly.comp (fst C V)).prod (snd C V))

theorem locate_candidates (q : Input) : (PairSearch.candidates (prepareSearch q).1).length ≤ 9 :=
  PairSearch.candidate_bound q.1

theorem phase_poly (a b : Bool) : ComputableInPolyTime (fun x : CNF Nat × Ends => phase x.1 x.2 a b)
    (encPair C U) C := by
  let endpoints := snd C U
  let left := endpoints.fst'.prod (const (encOut := B) a)
  let right := endpoints.snd'.prod (const (encOut := B) b)
  let once := TwoTerminal.restrict_poly.comp ((fst C U).prod left)
  exact TwoTerminal.restrict_poly.comp (once.prod right)

theorem projected_poly (a b : Bool) : ComputableInPolyTime (fun x : Input × Ends => projected x.1 x.2 a b) J C := by
  let q := fst Q U
  let branch := (phase_poly a b).comp (q.fst'.prod (snd Q U))
  exact Distributed.binaryProject_poly.comp (branch.prod q.snd')

attribute [local irreducible] projected in
theorem projectPair_poly : ComputableInPolyTime (fun x : Input × Ends => projectPair x.1 x.2) J F :=
  ((projected_poly false false).prod (projected_poly false true)).prod
    ((projected_poly true false).prod (projected_poly true true))

theorem projectBinary_poly : ComputableInPolyTime projectBinary Q F := by
  let dead := const (encIn := Q) (encOut := C) ([[]] : CNF Nat)
  exact (Distributed.binaryProject_poly.prod dead).prod (dead.prod dead)

theorem width_poly (k : Nat) : ComputableInPolyTime (fun f : CNF Nat => widthCheck f k) C B :=
  computableInPolyTime_all_length_le k

attribute [local irreducible] locate projectPair projectBinary in
theorem cells_poly : ComputableInPolyTime cells Q (encOption F) := by
  let thin := (width_poly 2).comp (fst C V)
  let wide := (width_poly 3).comp (fst C V)
  let direct := (optionSome F).comp projectBinary_poly
  let result := (optionSome F).comp projectPair_poly
  let choose := optionElimWithInput (body := fun q p => some (projectPair q p)) locate_poly (const none) result
  apply (thin.ite direct (wide.ite choose (const none))).of_enc_eq
  intro q
  cases h : locate q <;> simp [cells,h]

attribute [local irreducible] cells check in
theorem summary_poly : ComputableInPolyTime summary Q (encOption G) := by
  let read := (snd Q F).prod ((fst Q F).snd')
  let hit := check_poly.comp read
  apply (optionElimWithInput (body := fun (q : Input) t => check (t,q.2)) cells_poly (const none) hit).of_enc_eq
  intro q
  cases h : cells q <;> simp [summary,h]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw
