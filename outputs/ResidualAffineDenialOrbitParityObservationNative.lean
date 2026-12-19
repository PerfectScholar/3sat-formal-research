
import ResidualAffineDenialOrbitParityObservationCNF
import ResidualAffineCoverLeafNative
import ResidualAffineDenialOrbitConditionalOverlap

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ParityObservation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)

set_option maxRecDepth 17000
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev Q := encPair U B
private abbrev BB := encPair B B

private theorem singleton {A I : Type} {e : A ↪ List Bool} {s : I ↪ List Bool}
    {f : I → A} (p : ComputableInPolyTime f s e) : ComputableInPolyTime (fun x => [f x]) s (encList e) :=
  cons' p (const (encOut := encList e) [])

private theorem triple {A I : Type} {e : A ↪ List Bool} {s : I ↪ List Bool} {f g h : I → A}
    (p : ComputableInPolyTime f s e) (q : ComputableInPolyTime g s e)
    (r : ComputableInPolyTime h s e) :
    ComputableInPolyTime (fun x => [f x,g x,h x]) s (encList e) :=
  cons' p (cons' q (singleton r))

private theorem data_poly : ComputableInPolyTime data U N :=
  binary_mul' (const 2) unary_to_binary

private theorem accum_poly : ComputableInPolyTime accum U N :=
  binary_add' data_poly (const 1)

private theorem guardL_poly : ComputableInPolyTime guardL U N :=
  data_poly.comp (unary_add' id' (const 1))

private theorem guardR_poly : ComputableInPolyTime guardR U N :=
  data_poly.comp (unary_add' id' (const 2))

private theorem gate_poly : ComputableInPolyTime gate U E := by
  let names := triple (accum_poly.comp (unary_add' id' (const 1))) accum_poly data_poly
  exact encAffineEquation_mk_polyTime N names (const false)

private theorem terminal_poly : ComputableInPolyTime (fun p : Nat × Bool => terminal p.1 p.2) Q E :=
  encAffineEquation_mk_polyTime N (singleton (accum_poly.comp (fst U B))) (snd U B)

attribute [local irreducible] gate terminal in
theorem board_poly : ComputableInPolyTime (fun p : Nat × Bool => board p.1 p.2) Q G :=
  cons' (const start)
    (listAppend' ((map gate_poly).comp (unary_range' (fst U B))) (singleton terminal_poly))

private theorem pins_poly : ComputableInPolyTime visiblePins U G := by
  have pins := encAffineEquation_mk_polyTime N (singleton data_poly) (const true)
  exact (map pins).comp (unary_range' id')

def decideSymbolic (p : Nat × Bool) : Bool :=
  XORSAT.solve (visiblePins p.1 ++ board p.1 p.2)

attribute [local irreducible] visiblePins board in
theorem decideSymbolic_poly : ComputableInPolyTime decideSymbolic Q B :=
  XORSAT.computableInPolyTime_solve.comp (listAppend' (pins_poly.comp (fst U B)) board_poly)

theorem decideSymbolic_exact (n : Nat) (b : Bool) :
    decideSymbolic (n,b) = true ↔ (raw n b).Satisfiable :=
  (symbolic_decision n b).trans (raw_exact n b).symm

private theorem xorBlock_poly : ComputableInPolyTime xorBlock U C := by
  let i := fst U BB
  let phase := snd U BB
  let testL := (accum_poly.comp i).prod (bool_not.comp phase.fst')
  let testR := (data_poly.comp i).prod (bool_not.comp phase.snd')
  let result := (accum_poly.comp (unary_add' i (const 1))).prod
    (bool_xor.comp (phase.fst'.prod phase.snd'))
  have encode := mapWithInput (f := fun (i : Nat) (bc : Bool × Bool) =>
    [(accum i,!bc.1),(data i,!bc.2),(accum (i+1),Bool.xor bc.1 bc.2)])
    (const planes) (triple testL testR result)
  exact encode.of_enc_eq fun _ => rfl

attribute [local irreducible] xorBlock in
private theorem rawBoard_poly : ComputableInPolyTime (fun p : Nat × Bool => rawBoard p.1 p.2) Q C := by
  let pins := cons' (const (encOut := R) [(accum 0,false)])
    (singleton (singleton ((accum_poly.comp (fst U B)).prod (snd U B))))
  let gates := (flatten R).comp ((map xorBlock_poly).comp (unary_range' (fst U B)))
  exact listAppend' pins gates

private theorem rawDenial_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Bool × Bool => rawDenial p.1.1 p.1.2 p.2)
    (encPair (encPair U U) BB) R := by
  let ix := fst (encPair U U) BB
  let bc := snd (encPair U U) BB
  exact triple ((data_poly.comp ix.snd').prod (const true))
    ((guardL_poly.comp ix.fst').prod (bool_not.comp bc.fst'))
    ((guardR_poly.comp ix.fst').prod (bool_not.comp bc.snd'))

attribute [local irreducible] rawDenial in
private theorem rawFamily_poly : ComputableInPolyTime rawFamily U C := by
  let inner := mapWithInput (f := fun (p : Nat × Nat) bc => rawDenial p.1 p.2 bc) (const planes) rawDenial_poly
  exact flatMapWithInput (f := fun (n : Nat) i => planes.map (rawDenial n i)) (unary_range' id') inner

attribute [local irreducible] rawBoard rawFamily in
theorem raw_poly : ComputableInPolyTime (fun p : Nat × Bool => raw p.1 p.2) Q C :=
  listAppend' rawBoard_poly (rawFamily_poly.comp (fst U B))

/-- info: [(34, true), (34, false), (66, true), (66, false)] -/
#guard_msgs in
#eval [(4,oneParity 4),(4,!(oneParity 4)),(8,oneParity 8),(8,!(oneParity 8))].map
  fun (n,b) => ((raw n b).length,decideSymbolic (n,b))

/-- info: (none, none) -/
#guard_msgs in
#eval (ConditionalOverlap.run (query 4 (oneParity 4)),ConditionalOverlap.run (query 4 (!(oneParity 4))))

#print axioms raw_poly
#print axioms decideSymbolic_poly
#print axioms decideSymbolic_exact
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ParityObservation
