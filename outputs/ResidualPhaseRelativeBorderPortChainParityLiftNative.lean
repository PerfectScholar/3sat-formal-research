import ResidualPhaseRelativeBorderPortChainParityLift
import ResidualPhaseRelativeBorderPortChainEvenSolver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.ParityLift

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableArity computableInPolyTime_tableRows)
open Cslib.Complexity.CSP.EdgeSolver (checkModel checkModel_eq_true decideSAT)

def liftedSolve (net : Network) : Option Bool :=
  if narrow net then solveTables (lift (tables net)) else none

def solveExtended (net : Network) : Option Bool :=
  match Edge.solve net with
  | none => liftedSolve net
  | some b => some b

theorem liftedSolve_sound {net : Network} {b : Bool} (answer : liftedSolve net=some b) :
    b=true ↔ Feasible net := by
  unfold liftedSolve at answer
  split at answer
  · rename_i thin
    exact (solveTables_sound answer).trans ((lift_exact _).trans (tables_exact ((narrow_iff net).mp thin)))
  · simp at answer

theorem solveExtended_sound {net : Network} {b : Bool} (answer : solveExtended net=some b) :
    b=true ↔ Feasible net := by
  cases base : Edge.solve net with
  | none => exact liftedSolve_sound (by simpa [solveExtended,base] using answer)
  | some value => exact solve_sound (by simpa [solveExtended,base] using answer)

theorem solveExtended_original {net : Network} {b : Bool} (answer : Edge.solve net=some b) :
    solveExtended net=some b := by simp [solveExtended,answer]

theorem solveExtended_lifted {net : Network} {b : Bool} (answer : liftedSolve net=some b) :
    ∃ value, solveExtended net=some value := by
  cases base : Edge.solve net with
  | none => exact ⟨b,by simp [solveExtended,base,answer]⟩
  | some other => exact ⟨other,solveExtended_original base⟩

theorem liftedSolve_complete {net : Network} (valid : Valid net)
    (ready : ∀ d∈lift (tables net), d.rel.rows=[] ∨ IsEvenDeltaMatroid (Allowed d)) :
    ∃ b, liftedSolve net=some b := by
  let f := lift (tables net)
  have width : ∀ gs∈net, (scope gs).length≤3 := by
    intro gs used
    exact (scope_length gs).le.trans (valid.1 gs used).2.1
  have edge : EdgeInstance (double f) := by
    apply double_edge _ (lift_scope_nodup _ (tables_scope_nodup net))
    intro v
    exact lift_count_le _ (fun w => by rw [tables_count]; exact valid.2 w) v
  unfold liftedSolve
  rw [ite_eq_left ((narrow_iff net).mpr width)]
  change ∃ b, solveTables f=some b
  by_cases empty : hasEmpty f=true
  · exact ⟨false,by simp [solveTables,empty]⟩
  · have even := double_even f (fun d used => by
      rcases ready d used with nil | allowed
      · exact (empty (List.any_eq_true.mpr ⟨d,used,by simp [nil]⟩)).elim
      · exact allowed)
    exact ⟨decideSAT (double f),by simp [solveTables,empty,(checkModel_eq_true _).mpr ⟨edge,even⟩]⟩

private abbrev V := encNat
private abbrev B := encList encBool
private abbrev T := encTable
private abbrev C := encConstraint T V
private abbrev E := encodeTables

set_option maxHeartbeats 1200000

private theorem wordParity_poly : ComputableInPolyTime wordParity B encBool := by
  unfold wordParity
  simp only [List.foldr_eq_foldl]
  apply foldl_of_bounded_growth (encA := encBool) (encL := B) (encB := encBool)
    (id' (encIn := B)) (const false)
    (show ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2) (encPair encBool encBool) encBool
      from by fun_prop)
    (growth := 0)
  intro state value
  cases state <;> cases value <;> decide

theorem mark_poly : ComputableInPolyTime mark B B :=
  listAppend' id' (cons' wordParity_poly (const []))

theorem relation_poly : ComputableInPolyTime relation T T := by
  have arity := binary_add' computableInPolyTime_tableArity (const 1)
  have entries := (map mark_poly).comp computableInPolyTime_tableRows
  exact (arity.prod entries).of_enc_eq fun _ => rfl

theorem constraint_poly : ComputableInPolyTime constraint (encPair C encUnary) C := by
  let source := fst C encUnary
  let ordinal := unary_to_binary.comp (snd C encUnary)
  have even : ComputableInPolyTime firstName V V := binary_mul' (const 2) id'
  have names := (map even).comp (encConstraint_scope_polyTime source)
  have privateName := binary_add' (binary_mul' (const 2) ordinal) (const 1)
  have newNames := listAppend' names (cons' privateName (const []))
  exact encConstraint_mk_polyTime (relation_poly.comp (encConstraint_rel_polyTime source)) newNames

theorem lift_poly : ComputableInPolyTime lift E E :=
  (map constraint_poly).comp (zipIdx C)

theorem liftedSolve_poly : ComputableInPolyTime liftedSolve encodeNet (encOption encBool) :=
  narrow_poly.ite (solveTables_poly.comp (lift_poly.comp tables_poly)) (const none)

theorem solveExtended_poly : ComputableInPolyTime solveExtended encodeNet (encOption encBool) := by
  have found := (optionSome encBool).comp (snd encodeNet encBool)
  have code := solve_poly.optionElimWithInput (body := fun _ b => some b) liftedSolve_poly found
  exact code.of_enc_eq (fun net => by
    cases h : Edge.solve net <;> simp [solveExtended,h])

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.ParityLift
