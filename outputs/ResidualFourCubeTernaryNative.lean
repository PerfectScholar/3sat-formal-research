import ResidualFourCubeTernary

namespace CanonicalResidual.FourCube.Ternary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 950000
set_option maxRecDepth 10000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev M := encPair B (encPair B (encPair B B))
private abbrev S := encList M
private abbrev Q := encQuad
private abbrev D := encPair Q N

private theorem allowed_column_poly : ComputableInPolyTime
    (fun p : Quad × Nat => allowedColumn p.1 (admits p.1) p.2) D S := by
  let bits := encList B
  let input := encPair D B
  have cell : ComputableInPolyTime (fun p : (Quad × Nat) × Bool => mask p.1.1 p.1.2 p.2) input M :=
    mask_poly
  have check := contains (const (encOut := S) thinMasks) cell
  have allowed := filterWithInput (test := fun (p : Quad × Nat) b => admits p.1 p.2 b)
    (const (encOut := bits) [false,true]) check
  exact mapWithInput (f := fun (p : Quad × Nat) b => mask p.1 p.2 b) allowed cell

theorem obstruction_poly : ComputableInPolyTime obstruction Q B := by
  have live := allWithInput (test := fun (_ : Quad) t => !conflict t) terms_poly
    (bool_not.comp (conflict_poly.comp (snd Q R)))
  have cols := mapWithInput (f := fun q v => allowedColumn q (admits q) v) names_poly allowed_column_poly
  exact bool_and' live (contains (run_poly.comp cols) (const full))

theorem summary_poly : ComputableInPolyTime summary Q C := by
  have letters : ComputableInPolyTime (fun q : Quad => ThreeLiteralClosure.alphabet (terms q)) Q R :=
    (AutarkyProfile.dedup_poly L).comp ((flatten L).comp terms_poly)
  let pair := encPair Q R
  have forced := allWithInput (test := fun (p : Quad × Clause Nat) t => entails t p.2)
    (terms_poly.comp (fst Q R)) (entails_poly.comp ((snd pair R).prod (fst pair R).snd'))
  exact filterWithInput (test := fun q r => (terms q).all fun t => entails t r)
    (ThreeLiteralClosure.catalog_poly.comp letters) forced

theorem synth_poly : ComputableInPolyTime synth Q (encOption C) := by
  unfold synth
  exact obstruction_poly.ite (const none) ((optionSome C).comp summary_poly)

end CanonicalResidual.FourCube.Ternary
