import ResidualScopeGuardAnchorOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorOrder

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit Trial)
open ProjectionWidth.Unate (flip)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encPair C R
private abbrev K := encPair T L
private abbrev A := encPair L U

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem precedes_poly : ComputableInPolyTime (fun p : CNF Nat × (Lit × Lit) => precedes p.1 p.2.1 p.2.2)
    (encPair C (encPair L L)) B := by
  let ls := snd C (encPair L L)
  have row := cons' (flip_poly.comp ls.fst') (cons' ls.snd' (const []))
  have rows := cons' row (const (encOut := C) [])
  exact JointPivot.implies_poly.comp ((fst C (encPair L L)).prod rows)

theorem rank_poly : ComputableInPolyTime (fun p : Trial × Lit => rank p.1.1 p.1.2 p.2) K U := by
  let input := fst K L
  let params := input.fst'
  let pair := input.snd'.prod (snd K L)
  have test := precedes_poly.comp (params.fst'.prod pair)
  have before := filterWithInput (test := fun (p : Trial × Lit) (l : Lit) => precedes p.1.1 p.2 l)
    (fst T L).snd' test
  exact (length_list L).comp before

theorem ranked_poly : ComputableInPolyTime ranked T (encList A) :=
  mapWithInput (f := fun (p : Trial) l => (l,rank p.1 p.2 l)) (snd C R) ((snd T L).prod rank_poly)

theorem order_poly : ComputableInPolyTime order T R := by
  have comparison : ComputableInPolyTime
      (fun p : (Trial × (Lit × Nat)) × (Lit × Nat) => decide (p.2.2 ≤ p.1.2.2))
      (encPair (encPair T A) A) B :=
    unary_le' (snd (encPair T A) A).snd' (fst (encPair T A) A).snd'.snd'
  have sorted := insertionSortWithInput (r := fun (_ : Trial) (l r : Lit × Nat) => r.2 ≤ l.2)
    ranked_poly comparison
  exact (map (fst L U)).comp sorted

theorem solve_poly : ComputableInPolyTime solve T (encOption B) := by
  have short : ComputableInPolyTime GuardFactor.short R B := unary_le' (length_list L) (const 2)
  have frame := (filter short).comp (fst C R)
  exact GuardAnchorChain.solve_poly.comp ((fst C R).prod (order_poly.comp (frame.prod (snd C R))))

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorOrder
