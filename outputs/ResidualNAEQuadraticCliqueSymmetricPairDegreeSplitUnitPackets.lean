import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitApplication

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

abbrev TermPacket := Bool × (Key × Bool)

def pack : UnitTerm → TermPacket
  | .square v => (true,((v,v),false))
  | .product u v negative => (false,((u,v),negative))

abbrev encTermPacket := encPair encBool (encPair encKey encBool)
abbrev encTermPackets := encList encTermPacket
abbrev encCharge := encPair encNat encIntBin
abbrev encModel := encPair (encList encCharge) (encList encCoupling)
abbrev encCappedModel := encPair encUnary encModel

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev D := encCharge
private abbrev M := encModel
private abbrev T := encTermPacket
private abbrev Ts := encTermPackets

def cappedPackets (q : Nat × Model) : List TermPacket :=
  (q.2.1.flatMap fun d => List.replicate (min q.1 d.2.natAbs) (pack (.square d.1))) ++
    q.2.2.flatMap fun b => List.replicate (min q.1 b.2.natAbs)
      (pack (.product b.1.1 b.1.2 (decide (b.2 < 0))))

private theorem bounded_repeat_poly {α β : Type} {A : α ↪ List Bool} {B : β ↪ List Bool}
    {count : α → Nat} {item : α → β} (length : ComputableInPolyTime count A U)
    (make : ComputableInPolyTime item A B) :
    ComputableInPolyTime (fun a => List.replicate (count a) (item a)) A (encList B) := by
  let each := make.comp (fst A U)
  exact (mapWithInput (f := fun a (_ : Nat) => item a) (unary_range' length) each).of_enc_eq
    (fun _ => by simp [List.map_const'])

theorem capped_packets_poly : ComputableInPolyTime cappedPackets encCappedModel Ts := by
  let base := snd U M
  let capD := (fst encCappedModel D).fst'
  let charge := snd encCappedModel D
  let name := charge.fst'
  let countD := binary_min_unary' capD (intBin_natAbs.comp charge.snd')
  let square := (const (encOut := encBool) true).prod ((name.prod name).prod (const (encOut := encBool) false))
  let ds := flatMapWithInput (f := fun q (d : Nat × Int) =>
    List.replicate (min q.1 d.2.natAbs) (pack (.square d.1)))
    base.fst' (bounded_repeat_poly countD square)
  let capW := (fst encCappedModel W).fst'
  let bond := snd encCappedModel W
  let countW := binary_min_unary' capW (intBin_natAbs.comp bond.snd')
  let sign := intBin_lt' bond.snd' (const 0)
  let product := (const (encOut := encBool) false).prod (bond.fst'.prod sign)
  let bs := flatMapWithInput (f := fun q (b : Coupling) =>
    List.replicate (min q.1 b.2.natAbs) (pack (.product b.1.1 b.1.2 (decide (b.2 < 0)))))
    base.snd' (bounded_repeat_poly countW product)
  exact listAppend' ds bs

theorem capped_packets_exact (m : Model) {cap : Nat} (fits : magnitude m ≤ cap) :
    cappedPackets (cap,m) = (unitTerms m).map pack := by
  simp only [cappedPackets,unitTerms,List.map_append,List.map_flatMap,List.map_replicate]
  congr 1
  · apply List.flatMap_congr
    intro d hd
    have row := List.single_le_sum (fun z _ => Nat.zero_le z) d.2.natAbs
      (List.mem_map_of_mem (f := fun r : Nat × Int => r.2.natAbs) hd)
    unfold magnitude at fits
    rw [Nat.min_eq_right (show d.2.natAbs ≤ cap by omega)]
  · apply List.flatMap_congr
    intro b hb
    have row := List.single_le_sum (fun z _ => Nat.zero_le z) b.2.natAbs
      (List.mem_map_of_mem (f := fun r : Coupling => r.2.natAbs) hb)
    unfold magnitude at fits
    rw [Nat.min_eq_right (show b.2.natAbs ≤ cap by omega)]

#print axioms capped_packets_poly
#print axioms capped_packets_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native
