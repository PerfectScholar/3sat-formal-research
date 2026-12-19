import ResidualAffineCoverProjectedSource
import ResidualAffineClauseLearningNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)

set_option maxRecDepth 15500
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C N
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev O := encOption B

theorem eligible_poly : ComputableInPolyTime eligible P B := by
  let wide := beq (length_list L) (const 4)
  let target := anyWithInput (test := fun (_ : BoundedPivot.Input) r => r.length == 4)
    BoundedPivot.summary_poly (wide.comp (snd P R))
  exact bool_and' SinglePairPivot.eligible_poly target

theorem pick_poly : ComputableInPolyTime pick C (encOption N) :=
  findWithInput (test := fun f v => eligible (f,v)) (CNF.computableInPolyTime_vars N) eligible_poly

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  optionElimWithInput (body := fun f v => BoundedPivot.output (f,v)) pick_poly id' BoundedPivot.output_poly

theorem reduce_bits (f : CNF Nat) : (C (reduce f)).length ≤ (C f).length := by
  cases found : pick f with
  | none => simp only [reduce,found,Option.elim_none,le_refl]
  | some v =>
    simpa only [reduce,found,Option.elim_some] using
      (SinglePairPivot.output_encoding (f,v) (eligible_small (picked found).1))

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  (iterate_spec (length_list R) id' reduce_poly
    (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ budget => (reduce_bits g).trans budget)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem ordered_poly : ComputableInPolyTime ordered C C := by
  let keyPoly : ComputableInPolyTime key R N :=
    (fst N B).comp (headD (encA := L) (encL := R) (0,false))
  let arg := encPair C R
  exact insertionSortWithInput (r := fun (_ : CNF Nat) a b => key a ≤ key b) id'
    (binary_le' (keyPoly.comp (fst arg R).snd') (keyPoly.comp (snd arg R)))

theorem deny_poly : ComputableInPolyTime deny R G := by
  let flipped := (fst N B).prod (bool_not.comp (snd N B))
  exact map (AffineClauseLearning.pin_poly.comp flipped)

theorem compile_poly : ComputableInPolyTime compile C Q :=
  (const []).prod ((map deny_poly).comp (ordered_poly.comp prepare_poly))

theorem runOneSweepCNF_poly : ComputableInPolyTime runOneSweepCNF C O :=
  Learning.run_poly.comp compile_poly

theorem runCNF_poly : ComputableInPolyTime runCNF C O :=
  Iteration.run_poly.comp compile_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource

