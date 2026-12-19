import ResidualColourAnchoredRefinement
import ResidualColourTileKeysNative

namespace CanonicalResidual.ColourApexFold.AnchoredRefinement

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev H := TileKeys.encNetwork
private abbrev E := TileKeys.encPorts
private abbrev Record := encPair N N
abbrev encRanks := encList Record
private abbrev R := encRanks

set_option maxHeartbeats 800000

private theorem base_poly : ComputableInPolyTime base H N :=
  binary_add' (length_list_binary' (fst (encList N) (encList E))) (const (encOut := N) 3)

private theorem startValue_poly : ComputableInPolyTime (fun p : Edge × Nat => startValue p.1 p.2)
    (encPair E N) N := by
  let p := fst E N
  let x := snd E N
  exact ((beq x p.fst').ite (const (encOut := N) 1)
    ((beq x p.snd').ite (const (encOut := N) 2) (const (encOut := N) 0))).of_enc_eq
      (fun p => by simp only [startValue,beq_iff_eq])

attribute [local irreducible] startValue in
theorem start_poly : ComputableInPolyTime (fun p : Graph × Edge => start p.1 p.2) (encPair H E) R := by
  let p := fst (encPair H E) N
  let x := snd (encPair H E) N
  let stamp := startValue_poly.comp (p.snd'.prod x)
  exact mapWithInput (f := fun (p : Graph × Edge) x => (x,startValue p.2 x))
    (fst H E).fst' (x.prod stamp)

private theorem weight_poly : ComputableInPolyTime (fun p : (Graph × Ranks) × Nat => weight p.1.1 p.1.2 p.2)
    (encPair (encPair H R) N) N := by
  let p := fst (encPair H R) N
  let x := snd (encPair H R) N
  let old := (TileKeys.lookup_poly N 0).comp (p.snd'.prod x)
  let budget := unary_add' ((length_list N).comp p.fst'.fst')
    (const (encOut := encUnary) 2)
  exact binary_pow' (base_poly.comp p.fst') (binary_min_unary' budget old)

attribute [local irreducible] weight in
private theorem weights_poly : ComputableInPolyTime (fun p : Graph × Ranks => weights p.1 p.2)
    (encPair H R) R :=
  mapWithInput (f := fun (p : Graph × Ranks) x => (x,weight p.1 p.2 x)) (fst H R).fst'
    ((snd (encPair H R) N).prod weight_poly)

private abbrev Query := (Graph × Ranks × Ranks) × Nat
private abbrev Data := encPair H (encPair R R)
private abbrev Q := encPair Data N

attribute [local irreducible] TileKeys.lookup TileKeys.neighbourSum in
private theorem profile_poly : ComputableInPolyTime (fun p : Query => profile p.1.1 p.1.2.1 p.1.2.2 p.2) Q N := by
  let p := fst Data N
  let x := snd Data N
  let old := (TileKeys.lookup_poly N 0).comp (p.snd'.fst'.prod x)
  let q := fst Q N
  let y := snd Q N
  let names := p.fst'.fst'
  let edge := adjacent_poly.comp (q.fst'.fst'.prod (q.snd'.prod y))
  let around := filterWithInput (test := fun (p : Query) y => adjacent p.1.1 p.2 y) names edge
  let w := (TileKeys.lookup_poly N 0).comp (q.fst'.snd'.snd'.prod y)
  let atNeighbours := mapWithInput (f := fun (p : Query) y => TileKeys.lookup 0 p.1.2.2 y) around w
  have total : ComputableInPolyTime
      (fun p : Query => TileKeys.neighbourSum p.1.1 p.2 (TileKeys.lookup 0 p.1.2.2)) Q N := by
    unfold TileKeys.neighbourSum TileKeys.neighbours
    exact binary_sum.comp atNeighbours
  exact binary_add' old (binary_mul' (base_poly.comp p.fst') total)

attribute [local irreducible] weight profile in
private theorem tabulate_poly : ComputableInPolyTime (fun p : Graph × Ranks × Ranks =>
    p.1.1.map fun x => (x,profile p.1 p.2.1 p.2.2 x)) Data R :=
  mapWithInput (f := fun (p : Graph × Ranks × Ranks) x => (x,profile p.1 p.2.1 p.2.2 x))
    (fst H (encPair R R)).fst' ((snd Data N).prod profile_poly)

attribute [local irreducible] weights profile in
theorem profiles_poly : ComputableInPolyTime (fun p : Graph × Ranks => profiles p.1 p.2) (encPair H R) R :=
  tabulate_poly.comp ((fst H R).prod ((snd H R).prod weights_poly))

private theorem lower_poly : ComputableInPolyTime (fun p : Ranks × Nat => lower p.1 p.2) (encPair R N) N := by
  let p := fst (encPair R N) Record
  let r := snd (encPair R N) Record
  exact length_list_binary' (filterWithInput (test := fun (p : Ranks × Nat) r => r.2 < p.2)
    (fst R N) (binary_lt' r.snd' p.snd'))

attribute [local irreducible] lower in
theorem compact_poly : ComputableInPolyTime compact R R := by
  let p := fst R Record
  let r := snd R Record
  exact mapWithInput (f := fun (p : Ranks) r => (r.1,lower p r.2)) (id' (encIn := R))
    (r.fst'.prod (lower_poly.comp (p.prod r.snd')))

theorem step_poly : ComputableInPolyTime (fun p : Graph × Ranks => step p.1 p.2) (encPair H R) R :=
  compact_poly.comp profiles_poly

attribute [local irreducible] step start in
theorem refine_fixed_poly (rounds : Nat) :
    ComputableInPolyTime (fun p : Graph × Edge => refine p.1 p.2 rounds) (encPair H E) R := by
  induction rounds with
  | zero => exact start_poly
  | succ n ih =>
    simp only [refine,Function.iterate_succ_apply']
    exact step_poly.comp ((fst H E).prod ih)

end CanonicalResidual.ColourApexFold.AnchoredRefinement
