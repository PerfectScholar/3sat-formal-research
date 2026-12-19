import ResidualSplitPathSubsumption
import ResidualSplitPathCatalogNative

namespace CanonicalResidual.SemanticSupport.SplitPath.Subsumption

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open WidthThreeProjection (subsumes)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev P := encPair R R

private theorem key_poly : ComputableInPolyTime key L N :=
  binary_add' (binary_mul' (const 2) (fst N B)) ((snd N B).ite (const 1) (const 0))

theorem canonical_poly : ComputableInPolyTime canonical R R := by
  let scope := encPair R L
  exact insertionSortWithInput (r := fun (_ : Row) => precedes) (AutarkyProfile.dedup_poly L)
    (binary_le' (key_poly.comp (fst scope L).snd') (key_poly.comp (snd scope L)))

private theorem strict_poly : ComputableInPolyTime strict P B := by
  have covers : ComputableInPolyTime subsumes P B :=
    allWithInput (test := fun (x : Row × Row) l => x.2.contains l)
      (fst R R) (contains (fst P L).snd' (snd P L))
  exact bool_and' covers (bool_not.comp (covers.comp ((snd R R).prod (fst R R))))

theorem clean_poly : ComputableInPolyTime clean C C := by
  let Q := encPair C R
  have boardCost : ComputableInPolyTime board C C := (AutarkyProfile.dedup_poly R).comp (map canonical_poly)
  have pairs := ((snd Q R).prod (fst Q R).snd')
  have keepCost : ComputableInPolyTime (fun x : CNF Nat × Row => kept x.1 x.2) Q B :=
    bool_not.comp (anyWithInput (test := fun (x : CNF Nat × Row) s => strict (s,x.2))
      (fst C R) (strict_poly.comp pairs))
  exact (filterWithInput (test := kept) id' keepCost).comp boardCost

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) := by
  have retry := SplitPath.attempt_poly.comp clean_poly
  have verdict := (optionSome B).comp (snd C B)
  exact optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    SplitPath.attempt_poly retry verdict

end CanonicalResidual.SemanticSupport.SplitPath.Subsumption
