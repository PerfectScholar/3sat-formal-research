import ResidualBinaryPairScanSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Native enumeration and a native bound on all scans, including rejected pairs. -/
namespace CanonicalResidual.BinaryPairScan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev encRow := BatchBinary.encRow
abbrev encPosition := encPair encUnary encUnary
abbrev encState := LocalBinary.encState
private abbrev encFlagged := encPair encBool encState

private theorem erase_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => eraseAt p.1 p.2)
    (encPair encCNF encUnary) encCNF := by
  have head : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.take p.2) (encPair encCNF encUnary)
      (encList encRow) := listTakeWithInput (fst encCNF encUnary) (snd encCNF encUnary)
  have successor : ComputableInPolyTime (fun p : CNF Nat × Nat => p.2+1) (encPair encCNF encUnary)
      encUnary := by fun_prop
  exact listAppend' head (listDropWithInput (fst encCNF encUnary) successor)

private theorem read_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.getD p.2 [])
    (encPair encCNF encUnary) encRow := by
  simpa only [List.getD_eq_getElem?_getD] using
    (listGetDWithInput (fst encCNF encUnary) (snd encCNF encUnary) ([] : Clause Nat))

private theorem partition_poly : ComputableInPolyTime (fun p : CNF Nat × Position => partition p.1 p.2)
    (encPair encCNF encPosition) BatchBinary.encBatch := by
  have first := (fst encCNF encPosition).prod (snd encCNF encPosition).fst'
  have second := (erase_poly.comp first).prod (snd encCNF encPosition).snd'
  have initial : ComputableInPolyTime (fun p : CNF Nat × Position => p.1.getD p.2.1 [])
      (encPair encCNF encPosition) encRow := read_poly.comp first
  have remaining : ComputableInPolyTime (fun p : CNF Nat × Position => (eraseAt p.1 p.2.1).getD p.2.2 [])
      (encPair encCNF encPosition) encRow := read_poly.comp second
  have group := cons' initial (cons' remaining (const []))
  exact group.prod (erase_poly.comp second)

private theorem positions_poly : ComputableInPolyTime positions encCNF (encList encPosition) := by
  have n : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF encUnary := by fun_prop
  have m : ComputableInPolyTime (fun f : CNF Nat => f.length-1) encCNF encUnary := by fun_prop
  have outer := unary_range' n
  have inner := unary_range' m
  let pairIn := encPair encCNF encUnary
  have put : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Nat => (p.1.2,p.2))
      (encPair pairIn encUnary) encPosition :=
    ((fst pairIn encUnary).snd').prod (snd pairIn encUnary)
  exact flatMapWithInput outer (mapWithInput (inner.comp (fst encCNF encUnary)) put)

private abbrev encCandidate := encPair encState encPosition

private theorem from_state_poly : ComputableInPolyTime
    (fun p : State × Position => partition p.1.2 p.2) encCandidate BatchBinary.encBatch := by
  have pending : ComputableInPolyTime (fun p : State × Position => p.1.2) encCandidate encCNF :=
    (snd encCNF encCNF).comp (fst encState encPosition)
  have fields : ComputableInPolyTime (fun p : State × Position => (p.1.2,p.2))
      encCandidate (encPair encCNF encPosition) := pending.prod (snd encState encPosition)
  simpa only [Function.comp_def] using partition_poly.comp fields

private theorem inspect_poly : ComputableInPolyTime (fun p : State × Position => inspect p.1 p.2)
    encCandidate (encOption encCNF) :=
  BatchBinary.run_poly.comp (((fst encState encPosition).fst').prod from_state_poly.fst')

private theorem find_poly : ComputableInPolyTime find encState (encOption encPosition) :=
  findWithInput (positions_poly.comp (snd encCNF encCNF)) (optionIsSome inspect_poly)

set_option maxHeartbeats 550000 in
theorem advance_poly : ComputableInPolyTime advance encState (encOption encState) := by
  have attach : ComputableInPolyTime
      (fun p : (State × Position) × CNF Nat => (p.2,(partition p.1.1.2 p.1.2).2))
      (encPair encCandidate encCNF) encState :=
    (snd encCandidate encCNF).prod (from_state_poly.snd'.comp (fst encCandidate encCNF))
  have work : ComputableInPolyTime
      (fun p : State × Position => (inspect p.1 p.2).map (fun g => (g,(partition p.1.2 p.2).2)))
      encCandidate (encOption encState) :=
    optionMapWithInput (f := fun p g => (g,(partition p.1.2 p.2).2)) inspect_poly attach
  have direct : ComputableInPolyTime (fun s : State => (find s).elim none
      (fun p => (inspect s p).map fun g => (g,(partition s.2 p).2))) encState (encOption encState) :=
    optionElimWithInput (body := fun s p => (inspect s p).map fun g => (g,(partition s.2 p).2))
      find_poly (const none) work
  apply direct.of_enc_eq
  intro s
  unfold advance
  cases find s <;> rfl

private theorem step_poly : ComputableInPolyTime step encFlagged encFlagged := by
  have view := snd encBool encState
  have current : ComputableInPolyTime (fun t : Flagged => (true,t.2)) encFlagged encFlagged :=
    (const true).prod view
  have fresh : ComputableInPolyTime (fun p : Flagged × State => (false,p.2))
      (encPair encFlagged encState) encFlagged := (const false).prod (snd encFlagged encState)
  have move := optionElimWithInput (body := fun (_ : Flagged) s => (false,s))
    (advance_poly.comp view) current fresh
  have result := (fst encBool encState).ite id' move
  apply result.of_enc_eq
  rintro ⟨done,s⟩
  cases done
  · cases found : advance s <;> simp [step,found]
  · rfl

theorem saturate_poly : ComputableInPolyTime saturate encState encState := by
  have count : ComputableInPolyTime (fun s : State => s.2.length+1) encState encUnary := by fun_prop
  have init : ComputableInPolyTime (fun s : State => (false,s)) encState encFlagged :=
    (const false).prod id'
  have bound : PolyBounded (fun s : State => (encState s).length)
      (fun s => 2*(encState s).length+4) :=
    ((PolyBounded.const 2).mul .self).add (.const 4)
  have loop := (iterate_spec count init step_poly
    (fun s _ t => bits t.2 ≤ bits s)
    (fun _ => le_rfl)
    (fun _ _ t _ h => (step_bits t).trans h) bound
    (fun s _ t _ ok => by
      have boolSize : (encBool t.1).length = 1 := by cases t.1 <;> rfl
      change (encPair encBool (encPair encCNF encCNF) t).length ≤
        2*(encPair encCNF encCNF s).length+4
      rw [length_encPair,boolSize,length_encPair,length_encPair]
      unfold bits at ok
      omega)).1
  exact (snd encBool encState).comp loop

end CanonicalResidual.BinaryPairScan

#print axioms CanonicalResidual.BinaryPairScan.advance_poly
#print axioms CanonicalResidual.BinaryPairScan.saturate_poly
