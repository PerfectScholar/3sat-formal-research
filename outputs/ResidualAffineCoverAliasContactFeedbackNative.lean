import ResidualAffineCoverAliasContactFeedback
import ResidualAffineCoverAliasContactProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 9500
set_option maxHeartbeats 1450000

private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair B C
private abbrev T := encPair L (encPair L L)
private abbrev Q := encList T

private theorem triple_row_poly : ComputableInPolyTime tripleRow T R := by
  have flip : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
    (fst encNat B).prod (bool_not.comp (snd encNat B))
  let left := fst L (encPair L L)
  let tail := snd L (encPair L L)
  exact cons' (flip.comp left) (cons' (flip.comp tail.fst') (cons' (flip.comp tail.snd') (const [])))

theorem packet_poly : ComputableInPolyTime packet Q C :=
  listAppend' (map triple_row_poly) Projection.fromCache_poly

theorem proposals_poly : ComputableInPolyTime proposals C C := packet_poly.comp refuted_poly

theorem covers_poly : ComputableInPolyTime covers (encPair C R) B := by
  let pair := encPair C R
  let input := encPair pair R
  let size := length_list L
  have short : ComputableInPolyTime (fun s : (CNF Nat × Clause Nat) × Clause Nat =>
      decide (s.2.length ≤ s.1.2.length)) input B :=
    unary_le' (size.comp (snd pair R)) (size.comp (fst pair R).snd')
  have selected := filterWithInput (encIn := pair) (encA := R)
    (test := fun p r => decide (r.length ≤ p.2.length)) (fst C R) short
  exact Closure.covers_poly.comp (selected.prod (snd C R))

theorem fresh_poly : ComputableInPolyTime fresh C C := by
  have unique := AutarkyProfile.uniqueRows_poly.comp proposals_poly
  exact filterWithInput (encIn := C) (encA := R)
    (test := fun f r => !covers (f,r)) unique (bool_not.comp covers_poly)

theorem advance_poly : ComputableInPolyTime advance C C := listAppend' id' fresh_poly

theorem quota_poly : ComputableInPolyTime quota C encUnary := by
  have count := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have signedCount := unary_mul' (const 2) count
  exact unary_mul' (unary_mul' signedCount signedCount) (unary_add' (const 1) signedCount)

private def looseRows (n : Nat) : Nat := n + (2*n)*(2*n)*(1+2*n)

private def bitBudget (f : CNF Nat) : Nat :=
  let n := (C f).length
  (4*n+2)*((n+3)*looseRows n)+looseRows n

theorem iterate_encoding_bound (f : CNF Nat) (n : Nat) :
    (C (advance^[n] f)).length ≤
      (4*(C f).length+2)*(((C f).length+3)*looseRows (C f).length)+looseRows (C f).length := by
  let g := advance^[n] f
  let bits := (C f).length
  have count : f.distinctVars.length ≤ bits := by
    rw [CNF.length_distinctVars]
    exact (CNF.numVars_le_length_vars _).trans (SAT.length_vars_le f)
  have total : g.length ≤ looseRows bits := by
    have raw : f.length ≤ bits := length_le_length_encList R f
    have scale := Nat.mul_le_mul_left 2 count
    have extra : quota f ≤ (2*bits)*(2*bits)*(1+2*bits) :=
      Nat.mul_le_mul (Nat.mul_le_mul scale scale) (Nat.add_le_add_left scale 1)
    exact (iterate_length f n).trans (Nat.add_le_add raw extra)
  have inputWidth (r : Clause Nat) (hr : r ∈ f) : r.length ≤ bits+3 :=
    ((length_le_length_encList L r).trans (length_le_encList_of_mem R hr)).trans (Nat.le_add_right _ _)
  have width := iterate_width f n (bits+3) (by omega) inputWidth
  have literals := (CNF.length_vars_le_mul_length width).trans (Nat.mul_le_mul_left _ total)
  exact (HornPair.formula_encoding_from_names (iterate_names f n)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ literals) total)

private theorem bitBudget_poly : PolyBounded (fun f => (C f).length) bitBudget := by
  let norm (f : CNF Nat) := (C f).length
  have input : PolyBounded norm norm := PolyBounded.self
  have scaled : PolyBounded norm (fun f => 2*norm f) := (PolyBounded.const 2).mul input
  have rows : PolyBounded norm (fun f => looseRows (norm f)) :=
    input.add ((scaled.mul scaled).mul ((PolyBounded.const 1).add scaled))
  have items : PolyBounded norm (fun f => (norm f+3)*looseRows (norm f)) :=
    (input.add (.const 3)).mul rows
  have price : PolyBounded norm (fun f => 4*norm f+2) := ((PolyBounded.const 4).mul input).add (.const 2)
  exact (price.mul items).add rows

theorem drive_poly : ComputableInPolyTime drive S S := by
  let old := fst C C
  let extra := snd C C
  have output := ((listIsEmpty' R).comp extra).prod (listAppend' old extra)
  have step := output.comp (id'.prod fresh_poly)
  exact (fst B C).ite id' (step.comp (snd B C))

theorem close_poly : ComputableInPolyTime close C C := by
  have init : ComputableInPolyTime (fun f : CNF Nat => (false,f)) C S := (const false).prod id'
  have storage (f : CNF Nat) (n : Nat) : (S (drive^[n] (false,f))).length ≤ bitBudget f + 3 := by
    have size : (C (drive^[n] (false,f)).2).length ≤ bitBudget f := by
      rw [(drive_iterate f n).1]
      exact iterate_encoding_bound f n
    rw [length_encPair]
    cases flag : (drive^[n] (false,f)).1 <;>
      change 3 + (C (drive^[n] (false,f)).2).length ≤ _ <;>
      omega
  have run := ComputableInPolyTime.iterate quota_poly init drive_poly
    (bitBudget_poly.add (.const 3)) (fun f n _ => storage f n)
  exact (snd B C).comp run

theorem reject_poly : ComputableInPolyTime reject C B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (SourceTorso.binary_rows_poly.comp close_poly))

theorem rejectAfterEarlierClose_poly : ComputableInPolyTime rejectAfterEarlierClose C B := by
  have same : rejectAfterEarlierClose = reject ∘ Enumeration.Closure.close := by
    unfold rejectAfterEarlierClose Function.comp
    rfl
  rw [same]
  exact reject_poly.comp Enumeration.Closure.close_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback
