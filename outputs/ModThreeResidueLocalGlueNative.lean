import ModThreeResidueLocalGlueRank

/-! Keep every ambient label in binary while emitting the local packets. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 6100000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

enc_structure encCell : Cell where x : encNat, y : encNat, z : encNat, pole : encElem

private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encElem
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev CS := encList encCell
private abbrev I := encPair N (encPair U encCell)
private abbrev Q := encPair N CS

private abbrev PacketInput := Nat × Nat × Cell

private theorem name_poly (j : Fin 3) : ComputableInPolyTime (fun p => boundaryName p j) E N :=
  .of_finite _

private theorem rename_poly :
    ComputableInPolyTime (fun a : PacketInput × Nat => rename a.1.1 a.1.2.1 a.1.2.2 a.2)
      (encPair I N) N := by
  let p := fst I N
  let i := snd I N
  let cell := p.snd'.snd'
  let x : ComputableInPolyTime Cell.x encCell N := by fun_prop
  let y : ComputableInPolyTime Cell.y encCell N := by fun_prop
  let z : ComputableInPolyTime Cell.z encCell N := by fun_prop
  let pole : ComputableInPolyTime Cell.pole encCell E := by fun_prop
  let field := pole.comp cell
  let pick (j : Fin 3) := beq i ((name_poly j).comp field)
  let k := unary_to_binary.comp p.snd'.fst'
  let base := binary_add' p.fst' (binary_mul' (const 128) k)
  let last := binary_add' base i
  exact (pick 0).ite (x.comp cell) ((pick 1).ite (y.comp cell) ((pick 2).ite (z.comp cell) last))

theorem packet_poly :
    ComputableInPolyTime (fun a : PacketInput => packet a.1 a.2.1 a.2.2) I C := by
  let pole : ComputableInPolyTime Cell.pole encCell E := by fun_prop
  have source : ComputableInPolyTime positivePacket E encCNF := positive_packet_with_names_poly.fst'
  have get : ComputableInPolyTime (fun a : PacketInput => a.2.2.pole) I E :=
    pole.comp (snd N (encPair U encCell)).snd'
  have renamed : ComputableInPolyTime
      (fun a : PacketInput × Literal Nat =>
        (rename a.1.1 a.1.2.1 a.1.2.2 a.2.1,a.2.2)) (encPair I L) L :=
    (rename_poly.comp ((fst I L).prod (snd I L).fst')).prod (snd I L).snd'
  have rows : ComputableInPolyTime
      (fun p : PacketInput × Clause Nat => p.2.relabel (rename p.1.1 p.1.2.1 p.1.2.2))
      (encPair I R) R :=
    mapWith renamed (fst I R) (snd I R)
  have list : ComputableInPolyTime (fun a : PacketInput => positivePacket a.2.2.pole) I C :=
    source.comp get
  exact mapWith rows id' list

theorem assemble_poly :
    ComputableInPolyTime (fun a : Nat × List Cell => assemble a.1 a.2) Q C := by
  let inputs := fst Q U
  let j := snd Q U
  let cell := listGetDWithInput inputs.snd' j (⟨0,0,0,0⟩ : Cell)
  let render := packet_poly.comp (inputs.fst'.prod (j.prod cell))
  exact flatMapWithInput (encIn := Q) (encA := U) (encB := R)
    (f := fun (a : Nat × List Cell) j => packet a.1 j (readCell a.2 j))
    (unary_range' ((length_list encCell).comp (snd N CS))) render

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue
