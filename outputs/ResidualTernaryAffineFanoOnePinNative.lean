import ResidualTernaryAffineFanoOnePinSharp

/-! Native bit-time cost for producing the three sharp clause blocks. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev NS := encList N
private abbrev D := encPair NS B
private abbrev C := BatchBinary.encRow
private abbrev F := encCNF
private abbrev P := encPair N B
private abbrev Q := encPair P N
private abbrev Three := encPair F (encPair F F)

private theorem clause_poly : ComputableInPolyTime clause D C := by
  exact mapWithInput (f := fun (d : Entry) v => (v,d.2)) (fst NS B)
    ((snd D N).prod (fst D N).snd')

private theorem active_poly : ComputableInPolyTime
    (fun q : (Nat × Bool) × Entry => active q.1.1 q.1.2 q.2) (encPair P D) B := by
  let guard := fst P D
  let row := snd P D
  exact bool_or' (bool_not.comp (contains row.fst' guard.fst'))
    (bool_not.comp (beq row.snd' guard.snd'))

private theorem weak_poly : ComputableInPolyTime
    (fun q : (Nat × Bool) × Entry => weak q.1.1 q.1.2 q.2) (encPair P D) B := by
  let guard := fst P D
  let row := snd P D
  exact bool_and' (bool_not.comp (contains row.fst' guard.fst'))
    (bool_not.comp (beq row.snd' guard.snd'))

theorem balancedBlock_poly : ComputableInPolyTime
    (fun q : Nat × Bool => balancedBlock q.1 q.2) P F := by
  let test := bool_and' active_poly (bool_not.comp weak_poly)
  exact (map clause_poly).comp
    (filterWithInput (test := fun (q : Nat × Bool) d => strong q.1 q.2 d) (const entries) test)

theorem forceBlock_poly : ComputableInPolyTime
    (fun q : (Nat × Bool) × Nat => forceBlock q.1.1 q.1.2 q.2) Q F := by
  let pars := fst Q D
  let guard := pars.fst'
  let row := snd Q D
  let isActive := active_poly.comp (guard.prod row)
  let on := contains row.fst' guard.fst'
  let seen := contains row.fst' pars.snd'
  let wrong := bool_not.comp (beq row.snd' guard.snd')
  let test := bool_and' isActive (bool_or' on (beq seen wrong))
  exact (map clause_poly).comp
    (filterWithInput (test := fun (q : (Nat × Bool) × Nat) d => forcesEntry q.1.1 q.1.2 q.2 d)
      (const entries) test)

private theorem lineOf_poly : ComputableInPolyTime
    (fun q : Nat × Nat => lineOf q.1 q.2) (encPair N N) NS := by
  let pars := fst (encPair N N) NS
  let row := snd (encPair N N) NS
  let find := findWithInput (test := fun (q : Nat × Nat) l => l.contains q.1 && l.contains q.2)
    (const fanoTriples) (bool_and' (contains row pars.fst') (contains row pars.snd'))
  exact optionGetDWithInput find (const [])

theorem mate_poly : ComputableInPolyTime
    (fun q : Nat × Nat => mate q.1 q.2) (encPair N N) N := by
  let pars := fst (encPair N N) N
  let label := snd (encPair N N) N
  let find := findWithInput (test := fun (q : Nat × Nat) u => (u != q.1) && (u != q.2)) lineOf_poly
    (bool_and' (bool_not.comp (beq label pars.fst')) (bool_not.comp (beq label pars.snd')))
  exact optionGetDWithInput find (const 0)

def threeBlocks (q : (Nat × Bool) × Nat) : Form × Form × Form :=
  (forceBlock q.1.1 q.1.2 q.2,
    forceBlock q.1.1 q.1.2 (mate q.1.1 q.2),balancedBlock q.1.1 q.1.2)

theorem threeBlocks_poly : ComputableInPolyTime threeBlocks Q Three := by
  let guard := fst P N
  let target := snd P N
  let other := mate_poly.comp (guard.fst'.prod target)
  exact forceBlock_poly.prod ((forceBlock_poly.comp (guard.prod other)).prod (balancedBlock_poly.comp guard))

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin
