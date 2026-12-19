import ResidualNAEWireSemantics
import ResidualHornPairDepthOneNative
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT

namespace CanonicalResidual.NAE

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (encMark encMarks)

private abbrev encNames := encList encNat
private abbrev encRows := encList encNames
private abbrev encWire := encPair encNat encNat
private abbrev encIndex := encPair encMarks encUnary

theorem listFlatMap_poly {A B : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {f : A → List B} (h : ComputableInPolyTime f encA (encList encB)) :
    ComputableInPolyTime (fun xs => xs.flatMap f) (encList encA) (encList encB) :=
  flatMapWithInput (f := fun (_ : List A) (a : A) => f a) id'
    (h.comp (snd (encList encA) encA))

private theorem pairNat_poly : ComputableInPolyTime (fun p : Nat × Nat => Nat.pair p.1 p.2) encWire encNat := by
  let x := fst encNat encNat
  let y := snd encNat encNat
  have h := binary_lt.ite (binary_add' (binary_mul' y y) x)
    (binary_add' (binary_add' (binary_mul' x x) x) y)
  exact h.of_enc_eq fun _ => congrArg encNat (by simp only [Nat.pair,decide_eq_true_eq])

theorem pair_nat_poly : ComputableInPolyTime (fun p : Nat × Nat => Nat.pair p.1 p.2)
    (encPair encNat encNat) encNat := pairNat_poly

private theorem slotName_poly : ComputableInPolyTime slotName encNat encNat := by
  have paired := pairNat_poly.comp (id'.prod (const 0))
  exact binary_add' (binary_mul' (const 2) paired) (const 1)

private theorem slotRow_poly : ComputableInPolyTime slotRow encNat encNames := by
  have first : ComputableInPolyTime (fun i : Nat => 3*i) encNat encNat :=
    binary_mul' (const 3) id'
  have atSlot (j : Nat) : ComputableInPolyTime (fun i : Nat => slotName (3*i+j)) encNat encNat :=
    slotName_poly.comp (binary_add' first (const j))
  exact cons' (atSlot 0) (cons' (atSlot 1) (cons' (atSlot 2) (const [])))

private theorem indexed_poly :
    ComputableInPolyTime (fun f : CNF Nat => f.zipIdx) encCNF (encList encIndex) :=
  zipIdx encMarks

private theorem index_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => p.2) encIndex encNat :=
  unary_to_binary.comp (snd encMarks encUnary)

private theorem baseRows_poly : ComputableInPolyTime baseRows encCNF encRows :=
  (map (slotRow_poly.comp index_poly)).comp indexed_poly

private theorem rowWires_poly : ComputableInPolyTime rowWires encIndex (encList encWire) := by
  have first := binary_mul' (const 3) index_poly
  have read (j : Nat) : ComputableInPolyTime
      (fun p : Clause Nat × Nat => (3*p.2+j,(p.1.getD j (0,false)).1)) encIndex encWire :=
    (binary_add' first (const j)).prod ((EUThreeSAT.computableInPolyTime_literalAt j).comp
      (fst encMarks encUnary)).fst'
  exact cons' (read 0) (cons' (read 1) (cons' (read 2) (const [])))

theorem wires_poly : ComputableInPolyTime wires encCNF (encList encWire) :=
  (listFlatMap_poly rowWires_poly).comp indexed_poly

set_option maxHeartbeats 750000 in
theorem placedName_poly {limit : Nat} (g : EqualityGadget limit) :
    ComputableInPolyTime (fun p : Wire × Nat => placedName g p.1 p.2) (encPair encWire encNat) encNat := by
  let w := fst encWire encNat
  let v := snd encWire encNat
  have root := binary_mul' (const 2) w.snd'
  have slot := slotName_poly.comp w.fst'
  have pair := pairNat_poly.comp (w.fst'.prod (binary_add' v (const 1)))
  have aux := binary_add' (binary_mul' (const 2) pair) (const 1)
  have out := (decide_eq' v (const g.portA)).ite root ((decide_eq' v (const g.portB)).ite slot aux)
  apply out.of_enc_eq
  intro p
  by_cases a : p.2 = g.portA <;> by_cases b : p.2 = g.portB <;>
    simp [placedName,wireTag,codeName,slotName,a,b,Ne.symm g.apart]

set_option maxHeartbeats 750000 in
private theorem wireRows_poly {limit : Nat} (g : EqualityGadget limit) :
    ComputableInPolyTime (wireRows g) encWire encRows := by
  let input := encPair encWire encNames
  have line : ComputableInPolyTime
      (fun p : Wire × List Nat => p.2.map (placedName g p.1)) input encNames :=
    mapWithInput (f := fun (p : Wire × List Nat) v => placedName g p.1 v) (snd encWire encNames)
      ((placedName_poly g).comp ((fst input encNat).fst'.prod (snd input encNat)))
  exact mapWithInput (f := fun (p : Wire) r => r.map (placedName g p)) (const g.rows) line

theorem wiredRows_poly {limit : Nat} (g : EqualityGadget limit) :
    ComputableInPolyTime (wiredRows g) encCNF encRows :=
  listAppend' baseRows_poly ((listFlatMap_poly (wireRows_poly g)).comp wires_poly)

private theorem signs_poly : ComputableInPolyTime signs encNames encCNF := by
  have row (b : Bool) : ComputableInPolyTime (fun r : List Nat => r.map (·,b)) encNames encMarks :=
    map (id'.prod (const b))
  exact cons' (row true) (cons' (row false) (const []))

theorem encodeRows_poly : ComputableInPolyTime encodeRows encRows encCNF :=
  listFlatMap_poly signs_poly

theorem encoded_wired_poly {limit : Nat} (g : EqualityGadget limit) :
    ComputableInPolyTime (fun f => encodeRows (wiredRows g f)) encCNF encCNF :=
  encodeRows_poly.comp (wiredRows_poly g)

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.wiredRows_poly
#print axioms CanonicalResidual.NAE.encoded_wired_poly
