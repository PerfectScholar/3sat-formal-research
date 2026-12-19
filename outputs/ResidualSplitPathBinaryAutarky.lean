import ResidualSplitPathComponentPeel
import ResidualTwoTerminalEntry

/-! Find independently satisfiable binary interiors using degree levels and one-name cuts. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover)

abbrev Profile := List (Nat × Nat)

def degree (f : CNF Nat) (v : Nat) : Nat := (localRows f [v]).length

def profile (f : CNF Nat) : Profile := f.distinctVars.map fun v => (v,degree f v)

def levels (pf : Profile) : List Nat := (pf.map Prod.snd).dedup

def atLevel (pf : Profile) (k : Nat) : Names :=
  (pf.filter fun p => decide (p.2 ≤ k)).map Prod.fst

def without (vs : Names) (cut : Nat) : Names := vs.filter (· != cut)

def masks (f : CNF Nat) : List Names :=
  let pf := profile f
  (levels pf).map (atLevel pf) ++ f.distinctVars.map (without f.distinctVars)

def regions (f : CNF Nat) : List Names :=
  ((masks f).flatMap fun scope => discover (f,scope)).dedup

def trim (b : Names) (r : Clause Nat) : Clause Nat := r.filter fun l => b.contains l.1

def body (f : CNF Nat) (b : Names) : CNF Nat := (localRows f b).map (trim b)

def passes (f : CNF Nat) (b : Names) : Bool := TwoTerminal.finishBinary (body f b) == some true

def selected (f : CNF Nat) : List Names := (regions f).filter (passes f)

def erasedNames (f : CNF Nat) : Names := (selected f).flatten

def erase (f : CNF Nat) : CNF Nat := outsideRows f (erasedNames f)

def InternalModel (f : CNF Nat) (b : Names) : Prop :=
  ∃ a : Nat → Bool, ∀ r ∈ localRows f b, ∃ l ∈ r, l.1 ∈ b ∧ a l.1 = l.2

def BinaryBody (f : CNF Nat) (b : Names) : Prop :=
  ∀ r ∈ localRows f b, (trim b r).length ≤ 2

theorem body_model {f : CNF Nat} {b : Names} : (body f b).Satisfiable ↔ InternalModel f b := by
  unfold body CNF.Satisfiable InternalModel
  simp only [CNF.eval_map_eq_true_iff,Clause.eval_eq_true_iff,trim,List.mem_filter,List.contains_iff_mem]
  exact exists_congr fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_assoc

theorem passes_iff {f : CNF Nat} {b : Names} :
    passes f b = true ↔ BinaryBody f b ∧ InternalModel f b := by
  rw [← body_model]
  have fits : ((body f b).all fun r => decide (r.length ≤ 2)) = true ↔ BinaryBody f b := by
    simp [body,BinaryBody,List.all_eq_true]
  rw [passes,beq_iff_eq]
  change (if (body f b).all (fun r => decide (r.length ≤ 2)) then
    some (TwoSAT.solve (body f b)) else none) = some true ↔ _
  by_cases h : ((body f b).all fun r => decide (r.length ≤ 2)) = true
  · rw [ite_eq_left h,Option.some.injEq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    simp [BinaryBody,body]
  · have no : ¬ BinaryBody f b := fun yes => h (fits.mpr yes)
    rw [ite_eq_right h]
    simp [no]

theorem internal_free {f : CNF Nat} {b : Names} (inside : InternalModel f b) :
    OneTerminalBatch.Free f b := by
  classical
  obtain ⟨w,yes⟩ := inside
  intro a
  let ext (v : Nat) := if v ∈ b then w v else a v
  refine ⟨ext,fun _ off => ite_eq_right off,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
  obtain ⟨l,hl,toChange,sat⟩ := yes r hr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(ite_eq_left toChange).trans sat⟩

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ erasedNames f, b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ h => internal_free (passes_iff.mp (List.mem_filter.mp h).2).2) a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

theorem erase_sublist (f : CNF Nat) : (erase f).Sublist f := List.filter_sublist

def attempt (f : CNF Nat) : Option Bool :=
  (ComponentPeel.attempt f).elim (ComponentPeel.attempt (erase f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : ComponentPeel.attempt f = some b) :
    attempt f = some b := by simp [attempt,hit]

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : ComponentPeel.attempt f with
  | some _ => exact ComponentPeel.attempt_sound (by simpa [attempt,old] using hit)
  | none =>
    have next : ComponentPeel.attempt (erase f) = some b := by simpa [attempt,old] using hit
    exact (ComponentPeel.attempt_sound next).trans (erase_sat f)

theorem attempt_of_erased_reject {f : CNF Nat}
    (h : ComponentPeel.attempt (erase f) = some false) : attempt f = some false := by
  cases old : ComponentPeel.attempt f with
  | none => simpa [attempt,old] using h
  | some b =>
    cases b with
    | false => exact attempt_extends old
    | true =>
      have sat := (erase_sat f).mpr ((ComponentPeel.attempt_sound old).mp rfl)
      exact Bool.noConfusion ((ComponentPeel.attempt_sound h).mpr sat)

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky
