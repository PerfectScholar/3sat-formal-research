import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisFormula
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisModel

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 7800000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Base := GuardImplicationTable.encOracle
private abbrev O := encPinOracle
private abbrev M := encPair L L
private abbrev P := encPair (encPair R L) (encPair M M)
private abbrev Ps := encList P
private abbrev J := encPair P U
private abbrev E := encPair J B
private abbrev Es := encList E
private abbrev Pos := encPair O (encPair F F)
private abbrev Q := encPair (encPair O F) (encPair (encPair R L) M)

private theorem slots_poly : ComputableInPolyTime slots Ps Es := by
  let node := snd (encList J) J
  let two := cons' (node.prod (const (encOut := B) false))
    (cons' (node.prod (const (encOut := B) true)) (const (encOut := Es) []))
  exact (flatMapWithInput (f := fun (_ : List Numbered) n => [(n,false),(n,true)]) id' two).comp
    (ComputableInPolyTime.zipIdx P)

private theorem label_poly : ComputableInPolyTime label E N := by
  let i := (fst J B).snd'
  let b := (snd J B).ite (const (encOut := U) 1) (const (encOut := U) 0)
  exact (unary_to_binary.comp (unary_add' (unary_add' i i) b)).of_enc_eq
    (fun _ => by simp [label,Nat.two_mul])

private theorem kept_poly : ComputableInPolyTime kept E R := by
  let q := (fst E L).fst'.fst'
  let member := snd E L
  exact filterWithInput (test := fun (s : Slot) l => l != dropped s.1.1)
    (fst J B).fst'.fst'.fst' (bool_not.comp (beq member q.fst'.snd'))

private theorem witness_at_poly : ComputableInPolyTime witnessAt E L := by
  let p := (fst J B).fst'.snd'
  exact (snd J B).ite p.snd'.fst' p.fst'.fst'

attribute [local irreducible] kept in
private theorem output_at_poly : ComputableInPolyTime (fun p : Slot × Bool => outputAt p.1 p.2)
    (encPair E B) L := by
  let tail := kept_poly.comp (fst E B)
  let first := listGetDWithInput tail (const (encOut := U) 0) (0,false)
  let second := listGetDWithInput tail (const (encOut := U) 1) (0,false)
  let guard := bool_and' (snd E B) (unary_lt' (const (encOut := U) 1) ((length_list L).comp tail))
  exact guard.ite second first

attribute [local irreducible] outputAt witnessAt in
private theorem move_at_poly : ComputableInPolyTime (fun p : Slot × Bool => moveAt p.1 p.2)
    (encPair E B) M :=
  (witness_at_poly.comp (fst E B)).prod output_at_poly

attribute [local irreducible] pinCompatible in
private theorem stable_poly : ComputableInPolyTime
    (fun p : (PinOracle × CNF Nat) × ((Clause Nat × Lit) × Move) => stable p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) Q B := by
  let p := fst Q R
  let s := snd Q R
  let q := fst (encPair Q R) L
  let z := snd (encPair Q R) L
  let o := q.fst'.fst'.fst'
  let rule := q.fst'.snd'
  let d := rule.fst'.snd'
  let host := rule.snd'.fst'
  let next := rule.snd'.snd'
  let orig := pin_compatible_poly.comp (o.prod (d.prod z))
  let watched := pin_compatible_poly.comp (o.prod (host.prod z))
  let new := pin_compatible_poly.comp (o.prod (next.prod z))
  let safe := bool_or' (bool_not.comp orig) (bool_or' (bool_not.comp watched) new)
  let row := allWithInput
    (test := fun (p : ((PinOracle × CNF Nat) × ((Clause Nat × Lit) × Move)) × Clause Nat) z =>
      !pinCompatible p.1.1.1 p.1.2.1.2 z || (!pinCompatible p.1.1.1 p.1.2.2.1 z || pinCompatible p.1.1.1 p.1.2.2.2 z))
    (snd Q R) safe
  let scan := allWithInput
    (test := fun (p : (PinOracle × CNF Nat) × ((Clause Nat × Lit) × Move)) s => s == p.2.1.1 ||
      s.all fun z => !pinCompatible p.1.1 p.2.1.2 z || (!pinCompatible p.1.1 p.2.2.1 z || pinCompatible p.1.1 p.2.2.2 z))
    (fst (encPair O F) (encPair (encPair R L) M)).snd'
    (bool_or' (beq s p.snd'.fst'.fst') row)
  let inp := id' (encIn := Q)
  let y := inp.snd'.snd'.snd'
  exact bool_and' (pin_compatible_poly.comp (inp.fst'.fst'.prod (y.prod y))) scan


attribute [local irreducible] kept outputAt moveAt Cached.stable in
private theorem local_ok_poly :
    ComputableInPolyTime (fun x : (Cached.Position × Slot) × Bool => localOK x.1.1 x.1.2 x.2)
      (encPair (encPair Pos E) B) B := by
  let p := fst (encPair Pos E) B
  let b := snd (encPair Pos E) B
  let source := p.snd'.fst'.fst'.fst'
  let slot := p.snd'.prod b
  let o := p.fst'.fst'
  let ds := p.fst'.snd'.fst'
  let keep := contains (kept_poly.comp p.snd') (output_at_poly.comp slot)
  let stable := stable_poly.comp ((o.prod ds).prod (source.prod (move_at_poly.comp slot)))
  exact bool_and' keep stable

private theorem checks_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => Shared.check p.1 p.2)
    (encPair Base R) B := by
  let Z := encPair Base R
  let K := encPair Z L
  let a := fst K L
  let y := snd K L
  let each := Shared.compatible_poly.comp (a.fst'.fst'.prod (a.snd'.prod y))
  let row := allWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) y => compatible p.1.1 p.2 y)
    (fst Z L).snd' each
  let all := allWithInput (test := fun (q : Oracle × Clause Nat) x => q.2.all (compatible q.1 x))
    (snd Base R) row
  exact bool_and' (bool_not.comp (fst Base R).fst') all

private abbrev E2 := encPair E E
private abbrev Captured := encPair O E2

attribute [local irreducible] witnessAt Shared.check in
private theorem can_meet_poly :
    ComputableInPolyTime (fun p : PinOracle × (Slot × Slot) => canMeet p.1 p.2.1 p.2.2)
      Captured B := by
  let o := fst O E2
  let st := snd O E2
  let s := st.fst'
  let t := st.snd'
  let ds := s.fst'.fst'.fst'.snd'
  let dt := t.fst'.fst'.fst'.snd'
  let query := cons' o.snd' (cons' ds (cons' dt
    (cons' (witness_at_poly.comp s) (cons' (witness_at_poly.comp t) (const [])))))
  let distinct := bool_not.comp (beq s.fst'.snd' t.fst'.snd')
  exact bool_and' distinct (checks_poly.comp (o.fst'.prod query))

private abbrev B2 := encPair B B
private abbrev ByBits := encPair Captured B2

attribute [local irreducible] outputAt pinCompatible in
private theorem compatible_outputs_poly :
    ComputableInPolyTime (fun p : (PinOracle × (Slot × Slot)) × (Bool × Bool) =>
      compatibleOutputs p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) ByBits B := by
  let p := fst Captured B2
  let bits := snd Captured B2
  let x := output_at_poly.comp (p.snd'.fst'.prod bits.fst')
  let y := output_at_poly.comp (p.snd'.snd'.prod bits.snd')
  exact pin_compatible_poly.comp (p.fst'.prod (x.prod y))

private theorem emit_poly : ComputableInPolyTime (fun p : Bool × Clause Nat => emit p.1 p.2)
    (encPair B R) F :=
  (fst B R).ite (const []) (cons' (snd B R) (const []))

private theorem clause_literal_poly :
    ComputableInPolyTime (fun p : Slot × Bool => (label p.1,!p.2)) (encPair E B) L :=
  (label_poly.comp (fst E B)).prod (bool_not.comp (snd E B))

attribute [local irreducible] emit localOK label in
private theorem local_rules_poly :
    ComputableInPolyTime (fun p : Cached.Position × Slot => localRules p.1 p.2)
      (encPair Pos E) F := by
  let Z := encPair Pos E
  let p := fst Z B
  let b := snd Z B
  let lit := clause_literal_poly.comp (p.snd'.prod b)
  let row := cons' lit (const ([] : Clause Nat))
  let response := emit_poly.comp (local_ok_poly.prod row)
  exact flatMapWithInput (f := fun (p : Cached.Position × Slot) b =>
    emit (localOK p.1 p.2 b) [(label p.2,!b)]) (const (encOut := encList B) [false,true]) response

attribute [local irreducible] emit canMeet compatibleOutputs label in
private theorem joint_rules_poly :
    ComputableInPolyTime (fun p : PinOracle × (Slot × Slot) => jointRules p.1 p.2.1 p.2.2)
      Captured F := by
  let X := encPair Captured B
  let a := fst X B
  let y := snd X B
  let st := a.fst'.snd'
  let x := a.snd'
  let p := a.fst'.prod (x.prod y)
  let first := clause_literal_poly.comp (st.fst'.prod x)
  let last := clause_literal_poly.comp (st.snd'.prod y)
  let row := cons' first (cons' last (const ([] : Clause Nat)))
  let inner := flatMapWithInput (f := fun (p : (PinOracle × (Slot × Slot)) × Bool) y =>
    emit (compatibleOutputs p.1.1 p.1.2.1 p.1.2.2 p.2 y)
      [(label p.1.2.1,!p.2),(label p.1.2.2,!y)])
    (const (encOut := encList B) [false,true]) (emit_poly.comp ((compatible_outputs_poly.comp p).prod row))
  let outer := flatMapWithInput (f := fun (p : PinOracle × (Slot × Slot)) x =>
    [false,true].flatMap fun y =>
      emit (compatibleOutputs p.1 p.2.1 p.2.2 x y) [(label p.2.1,!x),(label p.2.2,!y)])
    (const (encOut := encList B) [false,true]) inner
  exact can_meet_poly.ite outer (const [])

attribute [local irreducible] localRules jointRules slots in
theorem rules_poly : ComputableInPolyTime (fun p : Cached.Position × List Plan => rules p.1 p.2)
    (encPair Pos Ps) F := by
  let Z := encPair Pos Es
  let p := fst Z E
  let s := snd Z E
  let one := flatMapWithInput (f := fun (p : Cached.Position × List Slot) s => localRules p.1 s)
    (snd Pos Es) (local_rules_poly.comp (p.fst'.prod s))
  let a := fst (encPair Z E) E
  let t := snd (encPair Z E) E
  let call := joint_rules_poly.comp (a.fst'.fst'.fst'.prod (a.snd'.prod t))
  let other := flatMapWithInput (f := fun (p : (Cached.Position × List Slot) × Slot) t =>
    jointRules p.1.1.1 p.2 t) p.snd' call
  let all := flatMapWithInput (f := fun (p : Cached.Position × List Slot) s =>
    p.2.flatMap (jointRules p.1.1 s)) (snd Pos Es) other
  exact (listAppend' one all).comp ((fst Pos Ps).prod (slots_poly.comp (snd Pos Ps)))

attribute [local irreducible] label readBit moveAt in
private theorem decoded_plan_poly :
    ComputableInPolyTime (fun p : Clause Nat × Numbered => decode (readBit p.1) p.2) (encPair R J) P := by
  let bits := fst R J
  let n := snd R J
  let move (b : Bool) :=
    let s := n.prod (const (encOut := B) b)
    let read := read_bit_poly.comp (bits.prod (label_poly.comp s))
    move_at_poly.comp (s.prod read)
  exact n.fst'.fst'.prod ((move false).prod (move true))

attribute [local irreducible] decode in
theorem decoded_poly : ComputableInPolyTime (fun p : Clause Nat × List Plan => decoded (readBit p.1) p.2)
    (encPair R Ps) Ps := by
  let Z := encPair R (encList J)
  let build := mapWithInput (f := fun (p : Clause Nat × List Numbered) item => decode (readBit p.1) item)
    (snd R (encList J)) (decoded_plan_poly.comp ((fst Z J).fst'.prod (snd Z J)))
  exact build.comp ((fst R Ps).prod ((ComputableInPolyTime.zipIdx P).comp (snd R Ps)))

theorem slot_move_poly :
    ComputableInPolyTime (fun p : Slot × Bool => moveAt p.1 p.2)
      (encPair E B) M :=
  move_at_poly

theorem slot_local_poly :
    ComputableInPolyTime (fun x : (Cached.Position × Slot) × Bool => localOK x.1.1 x.1.2 x.2)
      (encPair (encPair Pos E) B) B :=
  local_ok_poly

#print axioms rules_poly
#print axioms decoded_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis
