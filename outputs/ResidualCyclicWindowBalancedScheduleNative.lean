import ResidualCyclicWindowBalancedScheduleBound
import ResidualCyclicWindowBalancedSplitNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Mixed (meet_poly)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts
  (branchAnswer)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 4500000

private abbrev C := encCNF
private abbrev CList := encList C
private abbrev S := encList encReply
private abbrev U := encUnary
private abbrev I := encInstruction
private abbrev T := encCode
private abbrev O := encReply
private abbrev G := encGate

private theorem emitPhase_poly : ComputableInPolyTime emitPhase encPhase T := by
  let jobs := map (sumInl C encOp)
  let enter := (sumInr C encOp).comp ((sumInr O G).comp ((optionSome U).comp (length_list C)))
  let someCode := cons' enter jobs
  exact (optionElimWithInput (body := fun (_ : Phase) (fs : List Formula) => gather fs.length :: fs.map visit)
    (id' (encIn := encPhase)) (const [result (some false)])
    (someCode.comp (snd encPhase CList))).of_enc_eq (fun p => by cases p <;> rfl)

private theorem emitPlan_poly : ComputableInPolyTime emitPlan encPlan T :=
  cons' (const either) (listAppend' (emitPhase_poly.comp (fst encPhase encPhase))
    (emitPhase_poly.comp (snd encPhase encPhase)))

private theorem expand_poly (d : Nat) : ComputableInPolyTime (expand d) I T := by
  let ret := cons' ((sumInr C encOp).comp (sumInl O G)) (const [])
  let root := (sumElim ret emitPlan_poly).comp (step_poly d)
  let unchanged := cons' (sumInr C encOp) (const [])
  exact (sumElim root unchanged).of_enc_eq (fun op => by
    cases op with
    | inr _ => rfl
    | inl f => cases step d f <;> rfl)

theorem round_poly (d : Nat) : ComputableInPolyTime (round d) T T :=
  flatMapWithInput (f := fun (_ : Code) op => expand d op) (id' (encIn := T))
    ((expand_poly d).comp (snd T I))

private theorem stateBudget_polyBounded :
    PolyBounded (fun f : Formula => (C f).length) (fun f => stateBudget (C f).length) := by
  let bits := fun f : Formula => (C f).length
  have id : PolyBounded bits bits := PolyBounded.self
  exact (PolyBounded.const 1 |>.add ((PolyBounded.const 4).mul (id.pow 2))).mul
    (((PolyBounded.const 2).mul (id.add (.const 4))).add (.const 1))

theorem program_poly (d : Nat) : ComputableInPolyTime (program d) C T := by
  have time := unary_add' numVars_poly (const 1)
  have start := emitPhase_poly.comp phase_poly
  exact (iterate_spec time start (round_poly d)
    (fun f _ c => mass c ≤ 1 + 4 * f.numVars^2 ∧ ∀ t ∈ c, boundedToken (C f).length t)
    (fun f => ⟨init_mass f,init_tokens f⟩)
    (fun _ _ _ _ cert => ⟨(round_mass ..).trans cert.1,round_tokens cert.2⟩) stateBudget_polyBounded
    (fun _ _ _ _ cert => round_bits cert.1 cert.2)).1

private theorem joinReply_poly : ComputableInPolyTime branchAnswer (encPair O O) O := by
  let l := fst O O
  let r := snd O O
  let yes := const (encIn := encPair O O) (encOut := O) (some true)
  let no := const (encIn := encPair O O) (encOut := O) (some false)
  exact (bool_or' (beq l yes) (beq r yes)).ite yes
    ((bool_and' (beq l no) (beq r no)).ite no (const none))

private theorem applyGate_poly :
    ComputableInPolyTime (fun p : List Reply × Gate => applyGate p.2 p.1) (encPair S G) S := by
  let stack := id' (encIn := S)
  let h := listHeadDWithInput stack (const (none : Reply))
  let h' := listHeadDWithInput ((listTail O).comp stack) (const (none : Reply))
  let disj := joinReply_poly.comp (h.prod h')
  let either := cons' disj (listDropWithInput stack (const 2))
  let input := encPair S G
  let data := (fst input U).fst'
  let n := snd input U
  let both := cons' (meet_poly.comp (listTakeWithInput data n)) (listDropWithInput data n)
  exact optionElimWithInput (body := fun (p : List Reply × Gate) n => meet (p.1.take n) :: p.1.drop n)
    (snd S G) (either.comp (fst S G)) both

private theorem pulse_poly : ComputableInPolyTime
    (fun p : List Reply × Instruction => pulse (fun _ => none) p.2 p.1) (encPair S I) S := by
  let right := encPair (encPair S I) encOp
  have copy := cons' (snd right O) (fst right O).fst'.fst'
  have gate := applyGate_poly.comp ((fst right G).fst'.fst'.prod (snd right G))
  have rhs := sumElimWithInput (left := fun (p : (List Reply × Instruction) × (Reply ⊕ Gate)) r => r :: p.1.1)
    (right := fun p g => applyGate g p.1.1) (snd (encPair S I) encOp) copy gate
  let lhs := cons' (const (none : Reply)) (fst (encPair S I) C).fst'
  exact (sumElimWithInput (left := fun (p : List Reply × Instruction) (_ : Formula) => none :: p.1)
    (right := fun p t => t.elim (fun r => r :: p.1) (fun g => applyGate g p.1))
    (snd S I) lhs rhs).of_enc_eq (fun ⟨_,t⟩ => by rcases t with _ | (_ | _) <;> rfl)

private theorem push_bits (r : Reply) (s : List Reply) : (S (r :: s)).length ≤ (S s).length + 5 := by
  have size : (O r).length ≤ 2 := by cases r with
    | none => decide
    | some b => cases b <;> decide
  change (encList O (r :: s)).length ≤ (encList O s).length + 5
  rw [encList_cons,List.length_append,length_frame]
  omega

private theorem pulse_growth (s : List Reply) (t : Instruction) :
    (S (pulse (fun _ => none) t s)).length ≤ (S s).length + 5 := by
  rcases t with f | (r | g)
  · exact push_bits none s
  · exact push_bits r s
  · have fit (n : Nat) : (S (s.drop n)).length ≤ (S s).length :=
      length_encList_sublist O (List.drop_sublist n s)
    cases g with
    | none => exact (push_bits _ _).trans (Nat.add_le_add_right (fit 2) 5)
    | some n => exact (push_bits _ _).trans (Nat.add_le_add_right (fit n) 5)

private theorem eval_poly : ComputableInPolyTime
    (fun c => (stack (fun _ => none) c []).headD none) T O := by
  have folded := foldl_of_bounded_growth
    (step := fun (s : List Reply) (t : Instruction) => pulse (fun _ => none) t s)
    (listReverse I) (const ([] : List Reply)) pulse_poly pulse_growth
  have head := listHeadDWithInput folded (const (none : Reply))
  exact head.of_enc_eq (fun c => by rw [stack,List.foldr_eq_foldl_reverse])

theorem execute_poly (d : Nat) : ComputableInPolyTime (execute d) C O :=
  eval_poly.comp (program_poly d)

theorem wireExecute_poly (d : Nat) : ComputableInPolyTime (wireExecute d) encCopyQuery O :=
  wireDistinct_poly.ite ((execute_poly d).comp wireQuotient_poly) (const none)

theorem wireSolve_poly (d : Nat) : ComputableInPolyTime (wireSolve d) encCopyQuery O :=
  (wireExecute_poly d).of_enc_eq (fun q => congrArg O (wireExecute_agrees d q).symm)

def certifiedAccepts (d : Nat) (q : CopyQuery) : Bool :=
  copyCertificate q && (wireExecute d q == some true)

theorem certifiedAccepts_poly (d : Nat) :
    ComputableInPolyTime (certifiedAccepts d) encCopyQuery encBool :=
  bool_and' copyCertificate_poly (beq (wireExecute_poly d) (const (some true)))

/-- Only the satisfiable certified inputs need a completeness guarantee for this Boolean entry. -/
theorem P_eq_NP_of_schedule_yes_coverage (d : Nat)
    (complete : ∀ q, q ∈ cyclicWiredSAT → wireExecute d q = some true)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_certified_cycle_wires (certifiedAccepts d) (certifiedAccepts_poly d) _ enc
  intro q
  change (copyCertificate q && (wireExecute d q == some true)) = true ↔
    copyCertificate q = true ∧ (wiredFormula q).Satisfiable
  rw [Bool.and_eq_true,beq_iff_eq]
  refine ⟨fun ⟨cert,yes⟩ => ⟨cert,(wireExecute_exact yes).mp rfl⟩,?_⟩
  intro good
  exact ⟨good.1,complete q good⟩

#print axioms round_poly
#print axioms program_poly
#print axioms execute_poly
#print axioms wireExecute_poly
#print axioms wireSolve_poly
#print axioms P_eq_NP_of_schedule_yes_coverage

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule
