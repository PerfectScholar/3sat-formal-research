import ResidualCNFPinHallCriticalCache
import ResidualSemanticSupportFloodClosureNative
import ResidualLinearPacketCycleBatchNative

/-! Read empty and contradictory pin cofactors before dispatching the retained signed core. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundaryStates (Fits)

def terminalCNF (f : CNF Nat) : Option Bool :=
  if f.isEmpty then some true else if f.contains [] then some false else none

theorem terminalCNF_exact {f : CNF Nat} {b : Bool} (hit : terminalCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases empty : f = []
  · subst f
    simp [terminalCNF] at hit
    exact ⟨fun _ => ⟨fun _ => false,rfl⟩,fun _ => hit⟩
  have notEmpty : f.isEmpty = false := by
    cases f <;> simp_all
  have notTrue : ¬ f.isEmpty = true := by rw [notEmpty]; decide
  unfold terminalCNF at hit
  rw [ite_eq_right notTrue] at hit
  by_cases bad : f.contains [] = true
  · have nilRow := List.contains_iff_mem.mp bad
    have unsat : ¬ f.Satisfiable := by
      rintro ⟨a,ha⟩
      change (f.all (Clause.eval a)) = true at ha
      have wrong := List.all_eq_true.mp ha [] nilRow
      contradiction
    rw [ite_eq_left bad] at hit
    have value : b = false := (Option.some.inj hit).symm
    simp [value,unsat]
  · rw [ite_eq_right bad] at hit
    contradiction

def terminalOn (p : Ready × Clause Nat) : Option Bool :=
  if within (p.1.1,p.2) && decide (p.2.map Prod.fst).Nodup then
    terminalCNF (p.1.2.restrictList p.2)
  else none

def solveCriticalOn (p : Ready × Clause Nat) : Option Bool :=
  match terminalOn p with
  | none => solveOn p
  | some b => some b

theorem solveCriticalOn_exact {p : Problem} {pins : Clause Nat} {b : Bool}
    (hit : solveCriticalOn ((p.2,trim p),pins) = some b) :
    within (p.2,pins) = true ∧ (b = true ↔ ∃ a, p.1.eval a = true ∧ Fits a pins) := by
  let q : Ready × Clause Nat := ((p.2,trim p),pins)
  change (match terminalOn q with | none => solveOn q | some v => some v) = some b at hit
  by_cases covered : within (p.2,pins) = true
  · refine ⟨covered,?_⟩
    cases quick : terminalOn q with
    | none =>
      have old : decideSmall (trim p ++ pinRows pins) = some b := by
        simpa only [quick,solveOn,q,ite_eq_left covered] using hit
      exact (decideSmall_exact old).trans (prepared_exact p pins covered)
    | some ans =>
      simp only [quick,Option.some.injEq] at hit
      subst b
      by_cases distinct : (pins.map Prod.fst).Nodup
      · have h : terminalCNF ((trim p).restrictList pins) = some ans := by
          simpa [terminalOn,q,covered,distinct] using quick
        have equivalent :
            ((trim p).restrictList pins).Satisfiable ↔ (trim p ++ pinRows pins : CNF Nat).Satisfiable := by
          rw [CNF.satisfiable_restrictList_iff _ distinct]
          constructor
          · rintro ⟨a,agrees,sat⟩
            exact ⟨a,by
              rw [CNF.eval_append,Bool.and_eq_true]
              exact ⟨sat,(pinRows_exact pins a).mpr agrees⟩⟩
          · rintro ⟨a,sat⟩
            rw [CNF.eval_append,Bool.and_eq_true] at sat
            exact ⟨a,(pinRows_exact pins a).mp sat.2,sat.1⟩
        exact (terminalCNF_exact h).trans (equivalent.trans (prepared_exact p pins covered))
      · simp [terminalOn,q,covered,distinct] at quick
  · simp [q,terminalOn,solveOn,covered] at hit

def batchCriticalCofactor (b : CriticalBatch) : List (Option Bool) :=
  let ready := prepareCritical b
  ready.2.map fun pins => solveCriticalOn (ready.1,pins)

theorem batchCriticalCofactor_reply {b : CriticalBatch} {n : Nat} {ans : Bool}
    (hit : (batchCriticalCofactor b)[n]? = some (some ans)) :
    ∃ pins, b.2[n]? = some pins ∧ within (b.1.1.2 ++ b.1.2,pins) = true ∧
      (ans = true ↔ ∃ a, b.1.1.1.eval a = true ∧ Fits a pins) := by
  have ready := prepareCritical_exact b
  rw [batchCriticalCofactor,ready,List.getElem?_map] at hit
  cases row : b.2[n]? with
  | none => simp [prepare,row] at hit
  | some pins =>
    have reply : solveCriticalOn ((b.1.1.2 ++ b.1.2,
        trim (b.1.1.1,b.1.1.2 ++ b.1.2)),pins) = some ans := by
      simpa [prepare,row] using hit
    exact ⟨pins,rfl,solveCriticalOn_exact (p := (b.1.1.1,b.1.1.2 ++ b.1.2)) reply⟩

private abbrev C := encCNF
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Names := encList N
private abbrev E := encPair Names C
private abbrev W := encPair E R
private abbrev O := encOption encBool
private abbrev Input := encPair (encPair (encPair C Names) Names) C

private theorem terminalCNF_poly : ComputableInPolyTime terminalCNF C O :=
  (listIsEmpty' R).ite (const (some true))
    ((contains id' (const [])).ite (const (some false)) (const none))

private theorem terminalOn_poly : ComputableInPolyTime terminalOn W O := by
  let data := fst E R
  let pins := snd E R
  let pinNames := (map (fst N encBool)).comp pins
  let inputs := encPair Names R
  have covered : ComputableInPolyTime within inputs encBool := by
    unfold within
    exact allWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
      (snd Names R) (contains (fst inputs L).fst' (snd inputs L).fst')
  let fits := covered.comp (data.fst'.prod pins)
  let distinct := (ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch.nodup_poly N).comp pinNames
  let restrict := SemanticSupport.FloodClosure.restrictList_poly.comp (data.snd'.prod pins)
  exact (bool_and' fits distinct).ite (terminalCNF_poly.comp restrict) (const none)

theorem solveCriticalOn_poly : ComputableInPolyTime solveCriticalOn W O := by
  have machine := optionElimWithInput (body := fun (_ : Ready × Clause Nat) b => some b) terminalOn_poly
    solveOn_poly ((optionSome encBool).comp (snd W encBool))
  exact machine.of_enc_eq (fun p => by cases h : terminalOn p <;> simp [solveCriticalOn,h])

theorem batchCriticalCofactor_poly :
    ComputableInPolyTime batchCriticalCofactor Input (encList O) := by
  let q := encPair E C
  let each := solveCriticalOn_poly.comp ((fst q R).fst'.prod (snd q R))
  let replay := mapWithInput (f := fun (p : Ready × List (Clause Nat)) r => solveCriticalOn (p.1,r))
    (snd E C) each
  exact replay.comp prepareCritical_poly

#print axioms solveCriticalOn_exact
#print axioms batchCriticalCofactor_reply
#print axioms batchCriticalCofactor_poly

end CanonicalResidual.CNFPinHall
