import ResidualCNFParityEliminationSupportForestCNF
import ResidualCNFParityEliminationSupportProjectionNative
import ResidualUniqueAutarky
import ResidualAffineClauseLearningNative
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! Recognize the forest condition and solve exactly on accepted binary inputs. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn Equations encEqn encSystem)

private abbrev encEdge := encPair encNat encNat
private abbrev encEdges := encList encEdge
private abbrev encClause := BatchBinary.encRow

private theorem readName_poly (i : Nat) :
    ComputableInPolyTime (fun names : List Nat => names[i]?.getD 0) encSupportNames encNat := by
  simpa only [List.getD_eq_getElem?_getD] using
    listGetDWithInput (id' (encIn := encSupportNames)) (const (encOut := encUnary) i) (0 : Nat)

set_option maxHeartbeats 950000 in
theorem edgeOf_poly : ComputableInPolyTime edgeOf encSupportNames (encOption encEdge) := by
  have length := length_list encNat
  have one := decide_eq' length (const 1)
  have two := decide_eq' length (const 2)
  have u := readName_poly 0
  have v := readName_poly 1
  have ordered := binary_le' u v
  have lo := binary_add' (ite_decide ordered u v) (const 1)
  have hi := binary_add' (ite_decide ordered v u) (const 1)
  have single := (optionSome encEdge).comp ((const 0).prod (binary_add' u (const 1)))
  have pair := (optionSome encEdge).comp (lo.prod hi)
  apply (one.ite single (two.ite pair (const none))).of_enc_eq
  intro names
  match names with
  | [] | [_] | _::_::_::_ => rfl
  | [u,v] => simp [edgeOf,min_def,max_def]

theorem edgeId_poly : ComputableInPolyTime edgeId encEdge encNat :=
  binary_pair' (fst encNat encNat) (snd encNat encNat)

private theorem discard_poly : ComputableInPolyTime constantTrue encParityLiteral encBool := by
  let names := fst encSupportNames encBool
  let bit := snd encSupportNames encBool
  have isEmpty : ComputableInPolyTime (List.isEmpty : List Nat → Bool) encSupportNames encBool :=
    (decide_eq' (length_list encNat) (const 0)).of_enc_eq (fun names => by cases names <;> rfl)
  exact bool_and' (isEmpty.comp names) (bool_not.comp bit)

private theorem tautology_poly :
    ComputableInPolyTime (fun r : List ParityLiteral => r.any constantTrue) encParityRow encBool :=
  anyWithInput (test := fun (_ : List ParityLiteral) l => constantTrue l) (id' (encIn := encParityRow))
    (discard_poly.comp (snd encParityRow encParityLiteral))

theorem activeRows_poly : ComputableInPolyTime activeRows encParityCNF encParityCNF := by
  have reject := bool_not.comp (tautology_poly.comp (snd encParityCNF encParityRow))
  exact filterWithInput (test := fun (_ : ParityCNF) (r : List ParityLiteral) => !(r.any constantTrue))
    (id' (encIn := encParityCNF)) reject

private theorem edgeList_poly :
    ComputableInPolyTime (fun l : ParityLiteral => (edgeOf l.1).toList) encParityLiteral encEdges := by
  have edge := edgeOf_poly.comp (fst encSupportNames encBool)
  have pack := cons' (snd encParityLiteral encEdge) (const ([] : List Edge))
  have computed := optionElimWithInput (body := fun (_ : ParityLiteral) (e : Edge) => [e]) edge (const []) pack
  exact computed.of_enc_eq (fun l => by
    simp only [Function.comp_apply]
    cases edgeOf l.1 <;> rfl)

theorem supportEdges_poly : ComputableInPolyTime supportEdges encParityCNF encEdges := by
  have literals := (flatten encParityLiteral).comp activeRows_poly
  have step := edgeList_poly.comp (snd encParityCNF encParityLiteral)
  have edges := flatMapWithInput (f := fun (_ : ParityCNF) (l : ParityLiteral) => (edgeOf l.1).toList) literals step
  exact (AutarkyProfile.dedup_poly encEdge).comp edges

private theorem emitLiteral_poly : ComputableInPolyTime emitLiteral encParityLiteral encClause := by
  let lit := fst encParityLiteral encEdge
  let e := snd encParityLiteral encEdge
  have edge := edgeOf_poly.comp (fst encSupportNames encBool)
  have pair := (edgeId_poly.comp e).prod lit.snd'
  have computed := optionElimWithInput (body := fun (l : ParityLiteral) (e : Edge) => [(edgeId e,l.2)])
    edge (const []) (cons' pair (const []))
  exact computed.of_enc_eq (fun l => by
    simp only [emitLiteral,Function.comp_apply]
    cases edgeOf l.1 <;> rfl)

theorem toTwoCNF_poly : ComputableInPolyTime toTwoCNF encParityCNF encCNF := by
  have rows := flatMapWithInput (f := fun (_ : List ParityLiteral) l => emitLiteral l)
    (id' (encIn := encParityRow)) (emitLiteral_poly.comp (snd encParityRow encParityLiteral))
  exact (map rows).comp activeRows_poly

def testedRows (edges : List Edge) (e : Edge) : Equations :=
  edges.map fun d => ⟨[d.1,d.2],unitLabel e d⟩

private theorem testedRows_holds (edges : List Edge) (e : Edge) (p : Potential) :
    (testedRows edges e).Holds p ↔ Realizes edges (unitLabel e) p := by
  simp only [testedRows,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,Realizes,edgeBit]

def forestCheck (edges : List Edge) : Bool := edges.all fun e => XORSAT.solve (testedRows edges e)

theorem forestCheck_exact {edges : List Edge} (distinct : edges.Nodup) : forestCheck edges = true ↔ Forest edges := by
  have tests : forestCheck edges = true ↔ UnitRealizable edges := by
    simp only [forestCheck,List.all_eq_true,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,testedRows_holds,UnitRealizable]
  exact tests.trans ((freeLabels_iff_units distinct).symm.trans (forest_iff_freeLabels distinct).symm)

theorem testedRows_poly :
    ComputableInPolyTime (fun p : List Edge × Edge => testedRows p.1 p.2) (encPair encEdges encEdge) encSystem := by
  let input := encPair encEdges encEdge
  let e := (fst input encEdge).snd'
  let d := snd input encEdge
  let names := cons' d.fst' (cons' d.snd' (const ([] : List Nat)))
  have eqn := encAffineEquation_mk_polyTime encNat names (decide_eq' d e)
  exact mapWithInput (f := fun (p : List Edge × Edge) (d : Edge) => (⟨[d.1,d.2],unitLabel p.2 d⟩ : Eqn))
    (fst encEdges encEdge) eqn

theorem forestCheck_poly : ComputableInPolyTime forestCheck encEdges encBool :=
  allWithInput (test := fun (edges : List Edge) (e : Edge) => XORSAT.solve (testedRows edges e)) (id' (encIn := encEdges))
    (XORSAT.computableInPolyTime_solve.comp testedRows_poly)

private def shortSupport : List Nat → Bool
  | [] | [_] => true
  | [u,v] => u != v
  | _ => false

private theorem shortSupport_exact (names : List Nat) : shortSupport names = true ↔ names.length ≤ 2 ∧ names.Nodup := by
  match names with
  | [] | [_] | [_,_] | _::_::_::_ => simp [shortSupport]

private theorem shortSupport_poly : ComputableInPolyTime shortSupport encSupportNames encBool := by
  let len := length_list encNat
  have two := decide_eq' len (const 2)
  have narrow := unary_le' len (const 2)
  have distinct := bool_not.comp (decide_eq' (readName_poly 0) (readName_poly 1))
  apply (two.ite distinct narrow).of_enc_eq
  intro names
  match names with
  | [] | [_] | [_,_] | _::_::_::_ => rfl

def shapeCheck (f : ParityCNF) : Bool :=
  f.all fun row => decide (row.length ≤ 2) && row.all fun l => shortSupport l.1

theorem shapeCheck_exact (f : ParityCNF) : shapeCheck f = true ↔ Shape f := by
  simp only [shapeCheck,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,shortSupport_exact,Shape]

theorem shapeCheck_poly : ComputableInPolyTime shapeCheck encParityCNF encBool := by
  have narrow := unary_le' (length_list encParityLiteral) (const 2)
  have test := shortSupport_poly.comp (snd encParityRow encParityLiteral).fst'
  have literals := allWithInput (test := fun (_ : List ParityLiteral) (l : ParityLiteral) => shortSupport l.1)
    (id' (encIn := encParityRow)) test
  have rows := (bool_and' narrow literals).comp (snd encParityCNF encParityRow)
  exact allWithInput (test := fun (_ : ParityCNF) (row : List ParityLiteral) =>
    decide (row.length ≤ 2) && row.all fun l => shortSupport l.1) (id' (encIn := encParityCNF)) rows

def solveForest (f : ParityCNF) : Option Bool :=
  if shapeCheck f && forestCheck (supportEdges f) then some (TwoSAT.solve (toTwoCNF f)) else none

theorem solveForest_exact {f : ParityCNF} {b : Bool} (hit : solveForest f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  unfold solveForest at hit
  split at hit
  · rename_i accepted
    have known := Bool.and_eq_true_iff.mp accepted
    have shape := (shapeCheck_exact f).mp known.1
    have forest := (forestCheck_exact (supportEdges_nodup f)).mp known.2
    rw [← Option.some.inj hit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (toTwoCNF_width shape)]
    exact toTwoCNF_sat shape forest
  · cases hit

theorem solveForest_poly : ComputableInPolyTime solveForest encParityCNF (encOption encBool) := by
  have ready := bool_and' shapeCheck_poly (forestCheck_poly.comp supportEdges_poly)
  have solve := TwoSAT.computableInPolyTime_solve.comp toTwoCNF_poly
  exact ready.ite ((optionSome encBool).comp solve) (const none)

def solveRaw (f : CNF Nat) : Option Bool := (compileVisible f).bind solveForest

theorem solveRaw_exact {f : CNF Nat} {b : Bool} (hit : solveRaw f = some b) : b = true ↔ f.Satisfiable := by
  unfold solveRaw at hit
  cases compiled : compileVisible f with
  | none => simp [compiled] at hit
  | some g =>
    have solved : solveForest g = some b := by simpa [compiled] using hit
    rw [solveForest_exact solved]
    constructor
    · rintro ⟨a,sat⟩
      obtain ⟨model,yes,_⟩ := (compileVisible_exact f compiled a).mp sat
      exact ⟨model,yes⟩
    · rintro ⟨model,yes⟩
      exact ⟨model,(compileVisible_exact f compiled model).mpr ⟨model,yes,fun _ _ => rfl⟩⟩

theorem solveRaw_poly : ComputableInPolyTime solveRaw encCNF (encOption encBool) := by
  have native := optionElimWithInput (body := fun (_ : CNF Nat) g => solveForest g)
    compileVisible_poly (const none) (solveForest_poly.comp (snd encCNF encParityCNF))
  exact native.of_enc_eq (fun f => by unfold solveRaw; cases compileVisible f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest

#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.forestCheck_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.solveForest_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.solveRaw_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.solveRaw_poly
