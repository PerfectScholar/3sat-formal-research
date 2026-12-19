import ResidualBinarySaturationNative
import ResidualInterfaceRepairSchedule

/-! Use the saturated residual in the complete encoded 3-SAT decision procedure. -/
namespace CanonicalResidual.LocalBinary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

private theorem fold_pending_subset (rows : CNF Nat) (s : State) :
    (rows.foldl insertRow s).2 ⊆ rows ++ s.2 := by
  intro r found
  induction rows generalizing s with
  | nil => exact found
  | cons row rest ih =>
    have inStep := ih (insertRow s row) found
    rcases List.mem_append.mp inStep with tail | held
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ tail)
    · unfold insertRow at held
      cases chosen : tryRow s.1 row with
      | none =>
        simp only [chosen] at held
        rcases List.mem_cons.mp held with rfl | old
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ old)
      | some short =>
        simp only [chosen] at held
        exact List.mem_cons_of_mem _ (List.mem_append_right _ held)

private theorem sweep_pending_subset (s : State) : (sweep s).2 ⊆ s.2 := by
  intro r found
  have inFold : r ∈ (s.2.foldl insertRow (s.1,[])).2 := List.mem_reverse.mp found
  have original := fold_pending_subset s.2 (s.1,[]) inFold
  simpa using original

private theorem saturate_pending_subset (f : CNF Nat) : (saturate f).2 ⊆ f := by
  have inSource (i : Nat) : ((sweep^[i] (start f)).2) ⊆ f := by
    induction i with
    | zero => exact fun _ found => (List.mem_filter.mp found).1
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ found => ih (sweep_pending_subset _ found)
  exact inSource _

theorem saturate_width (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    ∀ c ∈ output (saturate f), c.length ≤ 3 := by
  intro c found
  rcases List.mem_append.mp found with core | pending
  · exact ((saturate_preserves f (fun _ => false)).1 c core).trans (by decide)
  · exact width c (saturate_pending_subset f pending)

theorem saturate_sat (f : CNF Nat) : (output (saturate f)).Satisfiable ↔ f.Satisfiable := by
  exact exists_congr fun a => by rw [(saturate_preserves f a).2]

def finishBinary (s : State) : Option Bool :=
  if s.2.isEmpty then some (TwoSAT.solve s.1) else none

theorem finishBinary_poly : ComputableInPolyTime finishBinary encState (encOption encBool) := by
  have h : ComputableInPolyTime (fun s : State => s.2.isEmpty) encState encBool := by
    fun_prop
  exact h.ite ((optionSome encBool).comp (TwoSAT.computableInPolyTime_solve.comp (fst encCNF encCNF)))
    (const none)

def tryBinary (f : CNF Nat) : Option Bool := finishBinary (saturate f)

theorem tryBinary_poly : ComputableInPolyTime tryBinary encCNF (encOption encBool) :=
  finishBinary_poly.comp saturate_poly

theorem binary_answer_correct (f : CNF Nat) (b : Bool) (answered : tryBinary f = some b) :
    b = true ↔ f.Satisfiable := by
  have test : (saturate f).2.isEmpty = true := by
    cases h : (saturate f).2.isEmpty
    · simp [tryBinary,finishBinary,h] at answered
    · rfl
  have empty := List.isEmpty_iff.mp test
  have answer : TwoSAT.solve (saturate f).1 = b := by simpa [tryBinary,finishBinary,test] using answered
  have width := (saturate_preserves f (fun _ => false)).1
  rw [← answer, TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have same : (saturate f).1.Satisfiable ↔ f.Satisfiable := by
    simpa [output,empty] using saturate_sat f
  exact (and_iff_right width).trans same

private def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

def decideWithLocalBinary (k cap : Nat) (f : CNF Nat) : Bool :=
  if widthTest f then
    let s := saturate f
    match finishBinary s with
    | some answer => answer
    | none => InterfaceRepairs.decideWithRepairs k cap (output s)
  else false

theorem decideWithLocalBinary_correct (k cap : Nat) (f : CNF Nat) :
    decideWithLocalBinary k cap f = true ↔ f ∈ ThreeSAT := by
  have tested : widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [widthTest,List.all_eq_true]
  cases guard : widthTest f with
  | false =>
    have wide : ¬(∀ r ∈ f, r.length ≤ 3) := by rw [← tested,guard]; decide
    simp [decideWithLocalBinary,guard,ThreeSAT,wide]
  | true =>
    have width := tested.mp guard
    have member : f ∈ ThreeSAT ↔ f.Satisfiable := and_iff_right width
    rw [member]
    simp only [decideWithLocalBinary,guard,ite_true]
    cases h : finishBinary (saturate f) with
    | some b =>
      exact binary_answer_correct f b h
    | none =>
      change InterfaceRepairs.decideWithRepairs k cap (output (saturate f)) = true ↔ f.Satisfiable
      rw [InterfaceRepairs.decideWithRepairs_correct]
      change ((∀ c ∈ output (saturate f), c.length ≤ 3) ∧ (output (saturate f)).Satisfiable) ↔ f.Satisfiable
      exact (and_iff_right (saturate_width f width)).trans (saturate_sat f)

end CanonicalResidual.LocalBinary

#print axioms CanonicalResidual.LocalBinary.tryBinary_poly
#print axioms CanonicalResidual.LocalBinary.decideWithLocalBinary_correct
