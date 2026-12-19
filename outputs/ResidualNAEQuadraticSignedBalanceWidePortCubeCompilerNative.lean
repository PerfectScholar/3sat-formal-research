import ResidualNAEQuadraticSignedBalanceWidePortCubeCompiler

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev J := encPair N R
private abbrev K := encPair N RS
private abbrev I := encPair N K

theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem anchor_poly : ComputableInPolyTime
    (fun q : Nat×Cube=>anchor q.1 q.2) J R := by
  let root := (fst N R).prod (const (encOut:=B) true)
  let c := snd N R
  let one := cons' root (const (encOut:=R) [])
  let two := cons' root one
  let three := cons' root two
  let single := beq ((length_list_binary L).comp c) (const 1)
  refine (((listIsEmpty' L).comp c).ite three (single.ite two one)).of_enc_eq ?_
  intro q
  by_cases empty : q.2.isEmpty
  · simp [anchor,empty]
  · by_cases h : q.2.length=1 <;> simp [anchor,empty,h,Function.comp_apply]

theorem row_poly : ComputableInPolyTime
    (fun q : Nat×Cube=>row q.1 q.2) J R :=
  listAppend' anchor_poly ((map flip_poly).comp (snd N R))

theorem bank_poly : ComputableInPolyTime
    (fun q : Nat×Cover=>bank q.1 q.2) K RS :=
  mapWithInput (f:=fun (q : Nat×Cover) c=>row q.1 c) (snd N RS)
    (row_poly.comp ((fst K R).fst'.prod (snd K R)))

theorem compile_poly : ComputableInPolyTime
    (fun q : Nat×Nat×Cover=>compile q.1 q.2.1 q.2.2) I RS := by
  let root := fst N K
  let ctx := snd N K
  let intermediate := bank_poly.comp (root.prod ctx.snd')
  exact Padding.Bank.compile_poly.comp (ctx.fst'.prod intermediate)

#print axioms anchor_poly
#print axioms bank_poly
#print axioms compile_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes
