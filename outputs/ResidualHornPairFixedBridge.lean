import ResidualHornPairSaturationNative
import PvsNPNativeBridge
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev FixedInput := {f : CNF Nat // (∀ r ∈ f, r.length ≤ 3) ∧ run f = f}

def encFixed : FixedInput ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

private def widthCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def reduceToFixed (f : CNF Nat) : FixedInput :=
  if h : widthCheck f then
    ⟨run f,run_width f 3 ((widthCheck_iff f).mp h),run_idempotent f⟩
  else
    ⟨run [[]],run_width [[]] 3 (by simp),run_idempotent [[]]⟩

theorem reduceToFixed_poly : ComputableInPolyTime reduceToFixed encCNF encFixed := by
  have check : ComputableInPolyTime widthCheck encCNF encBool := by unfold widthCheck; fun_prop
  apply (check.ite run_poly (const (run [[]]))).of_enc_eq
  intro f
  by_cases h : widthCheck f = true <;> simp [reduceToFixed,h,encFixed]

theorem reduceToFixed_correct (f : CNF Nat) : (reduceToFixed f).1.Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduceToFixed f).1.Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases h : widthCheck f = true
  · simpa [reduceToFixed,h] using run_sat f
  · have no : ¬ (run [[]]).Satisfiable := by rw [run_sat]; simp [CNF.Satisfiable,CNF.eval_cons]
    simp [reduceToFixed,h,no]

def FixedSAT : Set FixedInput := {f | f.1.Satisfiable}

theorem fixed_complete : NPComplete encFixed FixedSAT := by
  have front : PolyTimeReducible encCNF encFixed ThreeSAT FixedSAT :=
    ⟨reduceToFixed,reduceToFixed_poly,fun f => (reduceToFixed_correct f).symm⟩
  have project : ComputableInPolyTime (fun f : FixedInput => f.1) encFixed encCNF := by
    obtain ⟨d,e,code⟩ := (id' : ComputableInPolyTime id encCNF encCNF).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed encCNF FixedSAT ThreeSAT :=
    ⟨Subtype.val,project,fun f => Iff.intro (fun h => ⟨f.2.1,h⟩) And.right⟩
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans front⟩

theorem P_eq_NP_of_fixed_solver (ask : FixedInput → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ f, ask f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_correct f)) enc

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.fixed_complete
#print axioms CanonicalResidual.HornPair.P_eq_NP_of_fixed_solver
