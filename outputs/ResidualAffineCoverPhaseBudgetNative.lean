import ResidualAffineCoverPhaseBudget
import ResidualAffineObservationComponentsNative
import ResidualAffineSignalDependenceNative
import ResidualScopeExteriorBranchNative

namespace CanonicalResidual.PhaseJoin.AffineCoverPhaseBudget

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 13000
set_option maxHeartbeats 3300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Xs := encList N
private abbrev C := encCNF
private abbrev P := encPair XORSAT.encoding C
private abbrev Ps := encList P
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev L := encPair Xs B
private abbrev F := encCNFOver Xs
private abbrev A := encPair U Xs
private abbrev O := encOption B

theorem formula_poly : ComputableInPolyTime formula Q F := by
  have vars : ComputableInPolyTime (fun e : AffineRows.Eqn => e.vars) E Xs := by fun_prop
  have rhs : ComputableInPolyTime (fun e : AffineRows.Eqn => e.rhs) E B := by fun_prop
  have pos : ComputableInPolyTime positive E (encList L) :=
    cons' (vars.prod rhs) (const [])
  have neg : ComputableInPolyTime excluded G (encList L) :=
    map (vars.prod (bool_not.comp rhs))
  exact listAppend' ((map pos).comp (fst G D)) ((map neg).comp (snd G D))

theorem packets_poly : ComputableInPolyTime packets Q Ps :=
  AffineObservationRank.Components.pieces_poly.comp
    (AffineSignalProjection.Dependence.compile_poly.comp formula_poly)

theorem demand_poly : ComputableInPolyTime demand Ps N :=
  binary_sum.comp (map (binary_two_pow.comp ((length_list N).comp AffineObservationRank.coordinates_poly)))

theorem budget_poly : ComputableInPolyTime budget Q U := by
  let rows := unary_add' ((length_list E).comp (fst G D)) ((length_list G).comp (snd G D))
  let amount := unary_add' rows (const 1)
  exact (unary_mul' amount amount).of_enc_eq (fun q => by simp [budget,pow_two,Function.comp_apply])

theorem width_poly : ComputableInPolyTime (fun p : Nat × List Nat => width p.1 p.2) A U := by
  let r := (length_list N).comp (snd U Xs)
  let fit := binary_le' (binary_two_pow.comp r) (unary_to_binary.comp (fst U Xs))
  exact (fit.ite r (const 0)).of_enc_eq (fun p => by simp [width,Function.comp_apply])

theorem words_poly : ComputableInPolyTime (fun p : Nat × List Nat => words p.1 p.2) A (encList encBits) := by
  apply bitsEnumList_of_polyBounded width_poly
  apply PolyBounded.of_forall_le 1 1
  intro p
  have cap : p.1 ≤ (A p).length := by
    simp [A,encUnary_apply]
    omega
  unfold width
  split
  · simp only [Nat.pow_one,Nat.one_mul]
    omega
  · simp

theorem scan_poly : ComputableInPolyTime (fun p : Nat × Packet => scan p.1 p.2) (encPair U P) B := by
  let Side := encPair P A
  let make := (snd U P).prod ((fst U P).prod (AffineObservationRank.coordinates_poly.comp (snd U P)))
  let wordList := words_poly.comp (snd P A)
  let ctx := fst Side encBits
  let test := AffineObservationRank.phaseAccepts_poly.comp
    (ctx.fst'.prod (ctx.snd'.snd'.prod (bitsToList.comp (snd Side encBits))))
  have scanSide : ComputableInPolyTime
      (fun p : Packet × (Nat × List Nat) => (words p.2.1 p.2.2).any (AffineObservationRank.phaseAccepts p.1 p.2.2))
      Side B :=
    anyWithInput (test := fun (p : Packet × (Nat × List Nat)) w => AffineObservationRank.phaseAccepts p.1 p.2.2 w)
      wordList test
  exact scanSide.comp make

attribute [local irreducible] demand scan in
theorem solveWith_poly :
    ComputableInPolyTime (fun p : Nat × List Packet => solveWith p.1 p.2) (encPair U Ps) O := by
  let H := encPair U Ps
  let fit := binary_le' (demand_poly.comp (snd U Ps)) (unary_to_binary.comp (fst U Ps))
  let accept := scan_poly.comp ((fst H P).fst'.prod (snd H P))
  let all := allWithInput (test := fun (p : Nat × List Packet) q => scan p.1 q) (snd U Ps) accept
  exact (fit.ite ((optionSome B).comp all) (const none)).of_enc_eq
    (fun p => by simp [solveWith,Function.comp_apply])

attribute [local irreducible] solveWith budget packets in
theorem run_poly : ComputableInPolyTime run Q O := by
  unfold run
  exact solveWith_poly.comp (budget_poly.prod packets_poly)

#print axioms formula_poly
#print axioms packets_poly
#print axioms demand_poly
#print axioms budget_poly
#print axioms width_poly
#print axioms words_poly
#print axioms scan_poly
#print axioms solveWith_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineCoverPhaseBudget
