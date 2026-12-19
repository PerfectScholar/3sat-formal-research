import ResidualSemanticSupportNeutralFlood
import ResidualSemanticSupportPairBarrier

/-! Charge every proposed flood and both bounded tests using the raw binary encoding. -/
namespace CanonicalResidual.SemanticSupport.NeutralFlood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Ends)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair N Ns
private abbrev Q := encPair encCNF P

private theorem row_poly :
    ComputableInPolyTime (fun p : (Nat × Names) × Clause Nat => TwoTerminal.insideRow
      (p.1.1,p.1.1) p.1.2 p.2) (encPair P R) encBool := by
  let input := encPair P R
  let ctx := (fst input L).fst'
  let v := (snd input L).fst'
  let bound := beq v ctx.fst'
  exact allWithInput (snd P R) (bool_or' (bool_or' (contains ctx.snd' v) bound) bound)

private theorem cap_poly (k : Nat) :
    ComputableInPolyTime (fun ns : Names => decide (ns.length ≤ k)) Ns encBool :=
  unary_le' (length_list N) (const k)

theorem layout_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Names) => layout k p.1 p.2.1 p.2.2) Q encBool := by
  let input := snd encCNF P
  let inside := input.snd'
  have localPart := TwoTerminal.localRows_poly.comp ((fst encCNF P).prod inside)
  have fits := allWithInput (test := fun (p : CNF Nat × (Nat × Names)) r =>
    TwoTerminal.insideRow (p.2.1,p.2.1) p.2.2 r) localPart
    (row_poly.comp ((fst Q R).snd'.prod (snd Q R)))
  exact bool_and' (bool_and' (bool_and' (bool_not.comp ((listIsEmpty' N).comp inside))
    (bool_not.comp (contains inside input.fst'))) ((cap_poly k).comp inside)) fits

theorem pinnedRejects_poly (k : Nat) (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Names) =>
      Probe.scan k (pinned p.1 p.2.1 p.2.2 b)) Q encBool := by
  let input := snd encCNF P
  have outer := TwoTerminal.localRows_poly.comp ((fst encCNF P).prod input.snd')
  exact (Probe.scan_poly k).comp (TwoTerminal.restrict_poly.comp (outer.prod (input.fst'.prod (const b))))

theorem passes_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Names) => passes k p.1 p.2.1 p.2.2) Q encBool :=
  bool_and' (layout_poly k) (bool_and' (bool_not.comp (pinnedRejects_poly k false))
    (bool_not.comp (pinnedRejects_poly k true)))

theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Ends => offer k p.1 p.2) (encPair encCNF E) Ns := by
  let raw := fst encCNF E
  let pair := snd encCNF E
  let port := pair.fst'
  let seed := pair.snd'
  have closure := (TwoTerminal.flood_poly k).comp (raw.prod ((port.prod port).prod seed))
  have test := (passes_poly k).comp (raw.prod (port.prod closure))
  exact test.ite closure (const [])

theorem removed_poly (k : Nat) : ComputableInPolyTime (removed k) encCNF Ns := by
  have pairs := TwoTerminal.endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars N)
  have run := flatMapWithInput (f := offer k) pairs (offer_poly k)
  exact run.of_enc_eq (fun f => congrArg Ns (by simp [removed,plans,List.flatMap_def]))

set_option maxHeartbeats 1000000 in
theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) encCNF encCNF :=
  TwoTerminal.outsideRows_poly.comp (id'.prod (removed_poly k))

theorem prepare_encoding (k : Nat) (f : CNF Nat) : (encCNF (prepare k f)).length ≤ (encCNF f).length :=
  length_encList_sublist R (prepare_sublist k f)

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (PairComponents.Barrier.solveWithDedup f).orElse
    (fun _ => PairComponents.Barrier.solveWithDedup (prepare k f))

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h₀ : PairComponents.Barrier.solveWithDedup f with
  | none =>
    have hit : PairComponents.Barrier.solveWithDedup (prepare k f) = some b := by
      simpa [solve,h₀] using h
    exact (PairComponents.Barrier.solveWithDedup_sound hit).trans (prepare_sat k f)
  | some a =>
    exact PairComponents.Barrier.solveWithDedup_sound (h₀.trans (by simpa [solve,h₀] using h))

set_option maxHeartbeats 1000000 in
theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have prior := PairComponents.Barrier.solveWithDedup_poly
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) prior
    (prior.comp (prepare_poly k)) ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq fun f => by cases h : PairComponents.Barrier.solveWithDedup f <;> simp [solve,h]

theorem solve_preserves {k : Nat} {f : CNF Nat} {b : Bool}
    (found : PairComponents.Barrier.solveWithDedup f = some b) : solve k f = some b := by
  simp [solve,found]

end CanonicalResidual.SemanticSupport.NeutralFlood
