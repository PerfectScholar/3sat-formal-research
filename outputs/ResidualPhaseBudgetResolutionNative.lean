import ResidualPhaseBudgetResolution

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Budget

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Sparse (Query encQuery leftNames rightRows resource resolve)

theorem resource_poly : ComputableInPolyTime resource encSplit encUnary := by
  have count : ComputableInPolyTime leftCount encSplit encUnary :=
    ((length_list encCNF).comp Sparse.leftPhases_poly).of_enc_eq
      (fun s => by simp [leftCount,Sparse.leftPhases,List.length_flatMap])
  have head := (encoding_length encCNF).comp (fst encPairCNF encGroups).fst'
  exact unary_add' (encoding_length encSplit) (unary_mul' (const 8) (unary_mul' count head))

theorem admissible_poly : ComputableInPolyTime admissible encQuery encBool := by
  let source := fst encSplit encNat
  have free := bool_not.comp (contains (Sparse.rightNames_poly.comp source) (snd encSplit encNat))
  have limit := unary_le' (resource_poly.comp Sparse.resolve_poly) (resource_poly.comp source)
  exact bool_and' free limit

theorem pick_poly : ComputableInPolyTime pick encSplit (encOption encNat) :=
  findWithInput (test := fun (s : Split) v => admissible (s,v)) Sparse.leftNames_poly admissible_poly

theorem reduce_poly : ComputableInPolyTime reduce encSplit encSplit :=
  optionElimWithInput (body := fun (s : Split) v => resolve (s,v)) pick_poly id' Sparse.resolve_poly

theorem saturate_poly : ComputableInPolyTime saturate encSplit encSplit := by
  have fuel := (length_list encNat).comp Sparse.leftNames_poly
  have cap : PolyBounded (fun s : Split => (encSplit s).length) (fun s =>
      (encSplit s).length + 8 * ((encSplit s).length * (encSplit s).length)) :=
    PolyBounded.self.add ((PolyBounded.const 8).mul (PolyBounded.self.mul PolyBounded.self))
  exact (iterate_spec fuel id' reduce_poly (fun s _ now => resource now ≤ resource s)
    (fun _ => le_rfl) (fun _ _ now _ ok => (reduce_resource now).trans ok) cap
    (fun _ _ now _ ok => (Nat.le_add_right (encSplit now).length _).trans (ok.trans (Sparse.resource_bound _)))).1

theorem prepare_poly : ComputableInPolyTime prepare encSplit encSplit := saturate_poly.comp Sparse.prepare_poly

end CanonicalResidual.PhaseJoin.Neighbourhood.Budget

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.admissible_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.prepare_poly
