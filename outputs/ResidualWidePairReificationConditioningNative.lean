import ResidualWidePairReificationConditioning
import ResidualWidePairReificationNative
import ResidualWidePairConditionalCapacityNative

namespace CanonicalResidual.WidePairSupport.Reification.Conditioning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (denial)

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Query := encPair C R
private abbrev OB := encOption B

theorem replayUnits_poly : ComputableInPolyTime replayUnits Query C := by
  have flip : ComputableInPolyTime denial R R := map ((fst N B).prod (bool_not.comp (snd N B)))
  let cofactor := SemanticSupport.FloodClosure.restrictList_poly.comp ((fst C R).prod (flip.comp (snd C R)))
  let compiledCofactor := cofactor.comp ((compile_poly.comp (fst C R)).prod (snd C R))
  exact SemanticSupport.FloodClosure.restrictList_poly.comp
    (cofactor.prod (WidePairSupport.sourceUnits_poly.comp compiledCofactor))

theorem inspectBranch_poly : ComputableInPolyTime inspectBranch Query OB := by
  let raw := Capacity.inspect_poly.comp ConditionalCapacity.residual_poly
  let withUnits := Capacity.inspect_poly.comp replayUnits_poly
  refine (optionElimWithInput (body := fun (_ : CNF Nat × Clause Nat) b => some b)
    raw withUnits ((optionSome B).comp (snd Query B))).of_enc_eq ?_
  rintro ⟨f,q⟩
  let old := Capacity.inspect (ConditionalCapacity.residual f q)
  let next := Capacity.inspect (replayUnits (f,q))
  change OB (old.orElse fun _ => next) = OB (old.elim next some)
  cases old <;> rfl

end CanonicalResidual.WidePairSupport.Reification.Conditioning
