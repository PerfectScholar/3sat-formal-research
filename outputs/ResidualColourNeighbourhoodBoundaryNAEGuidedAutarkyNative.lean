import ResidualColourNeighbourhoodBoundaryNAEGuidedAutarky
import ResidualColourNeighbourhoodBoundaryNAERetainedNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.GuidedAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 20500
set_option maxHeartbeats 6000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev Q := encPair C V
private abbrev S := encPair Q V

private theorem pass_poly :
    ComputableInPolyTime (fun p : (Names × Names) × Row => pass p.1.1 p.1.2 p.2)
      (encPair (encPair V V) R) B := by
  let D := encPair (encPair V V) R
  let inside := RetainedBoundary.interior_poly.comp ((fst (encPair V V) R).snd'.prod (snd (encPair V V) R))
  let bit := contains (fst D N).fst'.fst' (snd D N)
  let yes := Clause.computableInPolyTime_eval
    (σ := fun (p : (Names × Names) × Row) x => read p.1.1 x) inside bit
  let no := Clause.computableInPolyTime_eval
    (σ := fun (p : (Names × Names) × Row) x => !(read p.1.1 x)) inside (bool_not.comp bit)
  exact bool_and' yes no

theorem bad_rows_poly :
    ComputableInPolyTime (fun p : (Formula × Names) × Names => badRows p.1.1 p.1.2 p.2) S C := by
  let ctx := fst S R
  let localF := TwoTerminal.localRows_poly.comp ((fst Q V).fst'.prod (snd Q V))
  let inputs := (ctx.fst'.snd'.prod ctx.snd').prod (snd S R)
  exact filterWithInput (test := fun (p : (Formula × Names) × Names) r => !(pass p.1.2 p.2 r))
    localF (bool_not.comp (pass_poly.comp inputs))

theorem trim_poly :
    ComputableInPolyTime (fun p : (Formula × Names) × Names => trim p.1.1 p.1.2 p.2) S V := by
  let bad := vars_poly.comp bad_rows_poly
  exact filterWithInput (test := fun (p : (Formula × Names) × Names) x =>
      !((badRows p.1.1 p.1.2 p.2).vars.contains x))
    (snd Q V) (bool_not.comp (contains (bad.comp (fst S N)) (snd S N)))

private theorem iterate_sublist (f : Formula) (guide : Names) (i : Nat) :
    ((trim f guide)^[i] f.distinctVars).Sublist f.distinctVars := by
  induction i with
  | zero => exact List.Sublist.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (trim_sublist ..).trans ih

theorem mask_poly : ComputableInPolyTime (fun p : Formula × Names => mask p.1 p.2) Q V := by
  let known := (CNF.computableInPolyTime_distinctVars N).comp (fst C V)
  exact iterateWith (step := fun (p : Formula × Names) h => trim p.1 p.2 h) id'
    ((length_list N).comp known) known trim_poly known.polyBounded_length
    (fun p i _ => length_encList_sublist N (iterate_sublist p.1 p.2 i))

theorem reduce_poly : ComputableInPolyTime (fun p : Formula × Names => reduce p.1 p.2) Q C :=
  TwoTerminal.outsideRows_poly.comp ((fst C V).prod mask_poly)

#print axioms trim_poly
#print axioms mask_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.GuidedAutarky
