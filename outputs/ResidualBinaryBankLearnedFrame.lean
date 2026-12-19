import ResidualBinaryBankHullNative
import ResidualTwoClauseBinaryConsequencesNative
import ResidualTwoTerminalEntry

/-! Learn binary consequences from the exterior, then summarize the four
local phases relative to that shared frame. Keep residual exterior clauses. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows localProjection)
open BoundaryStates (MajorityClosed)

namespace Outside
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
  (learned learned_width enrich enrich_model candidates_exact learned_exact)

def small (p : Input) : CNF Nat := (outsideRows p).filter fun r => decide (r.length ≤ 2)

def frame (p : Input) : CNF Nat := small p ++ learned (outsideRows p)

theorem frame_width (p : Input) : ∀ r ∈ frame p, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with prev | new
  · exact of_decide_eq_true (List.mem_filter.mp prev).2
  · exact learned_width _ _ new

theorem frame_sound (p : Input) (a : Nat → Bool) (holds : (outsideRows p).eval a = true) :
    (frame p).eval a = true := by
  have added : (enrich (outsideRows p)).eval a = true := (enrich_model _ _).trans holds
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  apply (CNF.eval_eq_true_iff ..).mp added r
  rcases List.mem_append.mp hr with old | fresh
  · exact List.mem_append_left _ (List.mem_filter.mp old).1
  · exact List.mem_append_right _ fresh

theorem frame_vars (p : Input) : (frame p).vars ⊆ (outsideRows p).vars := by
  intro v hv
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hr with prev | new
  · exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp prev).1,s,hl⟩
  · exact (candidates_exact.mp ((learned_exact _ _).mp new).1).2 (v,s) hl

end Outside

set_option maxHeartbeats 920000
set_option maxRecDepth 12500

def banks (p : Input) : Banks :=
  let base := Outside.frame p
  (JointPivot.pool p).map (base ++ ·)

theorem banks_width {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    ∀ f ∈ banks p, ∀ r ∈ f, r.length ≤ 2 := by
  intro g hg r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
  exact (List.mem_append.mp hr).elim (Outside.frame_width p r) (localBank_width wide hq r)

theorem banks_size (p : Input) : (banks p).length ≤ 4 := by
  simp [banks,JointPivot.pool]

theorem banks_model (p : Input) (a : Nat → Bool) :
    Models (banks p) a ↔ (Outside.frame p).eval a = true ∧ (localProjection p).eval a = true := by
  rw [← JointPivot.pool_eval]
  constructor
  · rintro ⟨g,hg,on⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    have both := Bool.and_eq_true_iff.mp (show ((Outside.frame p).eval a && q.eval a) = true by
      simpa only [CNF.eval_append] using on)
    exact ⟨both.1,q,hq,both.2⟩
  · rintro ⟨base,q,hq,on⟩
    refine ⟨_,List.mem_map_of_mem hq,?_⟩
    simp only [CNF.eval_append,Bool.and_eq_true,base,on,and_self]

theorem contextual_check_iff {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    exactCheck (banks p) = true ↔
      MajorityClosed (fun a => (Outside.frame p).eval a = true ∧ (localProjection p).eval a = true) := by
  rw [exactCheck_iff_majority (banks_size p) (banks_width wide)]
  constructor
  · intro valid a b c ha hb hc
    exact (banks_model ..).mp (valid a b c ((banks_model ..).mpr ha) ((banks_model ..).mpr hb) ((banks_model ..).mpr hc))
  · intro valid a b c ha hb hc
    exact (banks_model ..).mpr (valid a b c ((banks_model ..).mp ha) ((banks_model ..).mp hb) ((banks_model ..).mp hc))

theorem contextual_summary_complete {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    (summary (banks p)).isSome = true ↔
      ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 2) ∧
        ∀ a : Nat → Bool, GuardedCoreProjection.Projects g (names (banks p)) a ↔
          (Outside.frame p).eval a = true ∧ (localProjection p).eval a = true := by
  rw [summary_iff (banks_size p) (banks_width wide)]
  simp only [banks_model]

def kept (p : Input) (g : CNF Nat) : CNF Nat :=
  (outsideRows p).filter fun r => !JointPivot.implies (g,[r])

def finish (p : Input) (g : CNF Nat) : CNF Nat := (g ++ kept p g).dedup

theorem finish_exact {p : Input} {g : CNF Nat} (binary : ∀ r ∈ g, r.length ≤ 2) (a : Nat → Bool) :
    (finish p g).eval a = true ↔ g.eval a = true ∧ (outsideRows p).eval a = true := by
  have row (r : Clause Nat) :
      JointPivot.implies (g,[r]) = true ↔ ∀ b, g.eval b = true → r.eval b = true := by
    rw [JointPivot.implies_spec g [r] binary]
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  simp only [finish,CNF.eval_eq_true_iff,List.mem_dedup,List.mem_append]
  constructor
  · intro h
    have base (r : Clause Nat) (hr : r ∈ g) := h r (Or.inl hr)
    refine ⟨base,fun r hr => ?_⟩
    cases check : JointPivot.implies (g,[r]) with
    | false => exact h r (Or.inr (List.mem_filter.mpr ⟨hr,by simp [check]⟩))
    | true => exact (row r).mp check a ((CNF.eval_eq_true_iff ..).mpr base)
  · rintro ⟨base,tail⟩ r (inside | retained)
    · exact base r inside
    · exact tail r (List.mem_filter.mp retained).1

def narrowPass (p : Input) : Option (CNF Nat) := (summary (banks p)).map (finish p)

theorem narrowPass_spec {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    ∃ g, summary (banks p) = some g ∧ out = finish p g ∧
      (∀ r ∈ g, r.length ≤ 2) ∧ (∀ a, g.eval a = true ↔ Models (banks p) a) := by
  obtain ⟨g,used,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨fit,exactModel,_⟩ := summary_exact (banks_size p) (banks_width wide) used
  exact ⟨g,used,rfl,fit,exactModel⟩

theorem narrowPass_exact {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) (a : Nat → Bool) :
    out.eval a = true ↔ (PairProjection.project p).eval a = true := by
  obtain ⟨g,_,rfl,binary,meaning⟩ := narrowPass_spec hit wide
  rw [finish_exact binary a,meaning a,banks_model,PairProjection.project,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨⟨_,localModel⟩,outer⟩ => ⟨outer,localModel⟩,
    fun ⟨outer,localModel⟩ => ⟨⟨Outside.frame_sound p a outer,localModel⟩,outer⟩⟩

theorem narrowPass_projects {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true :=
  (narrowPass_exact hit wide a).trans (PairProjection.project_exact p a)

theorem narrowPass_sat {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    out.Satisfiable ↔ p.1.Satisfiable :=
  (exists_congr (narrowPass_exact hit wide)).trans (PairProjection.project_sat p)

theorem narrowPass_wide_rows {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) {r : Clause Nat}
    (used : r ∈ out) (large : 2 < r.length) :
    r ∈ outsideRows p := by
  obtain ⟨g,_,rfl,binary,_⟩ := narrowPass_spec hit wide
  rcases List.mem_append.mp (List.mem_dedup.mp used) with base | tail
  · exact (Nat.not_lt_of_ge (binary r base) large).elim
  · exact (List.mem_filter.mp tail).1

theorem narrowPass_width {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    (wide : ∀ r ∈ p.1, r.length ≤ 3) : ∀ r ∈ out, r.length ≤ 3 := by
  intro r hr
  by_cases large : 2 < r.length
  · exact wide r (List.mem_filter.mp (narrowPass_wide_rows hit wide hr large)).1
  · omega

def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

theorem widthCheck_exact (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def tryProject (p : Input) : Option (CNF Nat) :=
  if widthCheck p.1 then narrowPass p else none

def decideAt (p : Input) : Option Bool := (tryProject p).bind TwoTerminal.finishBinary

theorem decideAt_exact {p : Input} {b : Bool} (hit : decideAt p = some b) :
    b = true ↔ p.1.Satisfiable := by
  obtain ⟨out,projected,solved⟩ := Option.bind_eq_some_iff.mp hit
  unfold tryProject at projected
  split at projected
  · next wide =>
    exact (TwoTerminal.finishBinary_sound solved).trans (narrowPass_sat projected ((widthCheck_exact _).mp wide))
  · contradiction

end CanonicalResidual.BinaryBankHull.LearnedFrame
