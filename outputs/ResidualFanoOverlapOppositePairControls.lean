import ResidualFanoOverlapOppositePairNative
import ResidualFanoOverlapOppositePairIsolation

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open Projection (packet equations)
open Feedback (Base Plan plan plan_binary)
open Feedback.Cofactor.Saturation (extend saturate)
open Feedback.Cofactor.Saturation.Isolated (one Profiles)

set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

def first : Site := ((0,1,4),5,20,21,22)
def middle : Site := ((1,2,6),7,23,24,25)
def last : Site := ((2,3,8),9,26,27,28)
def sites : List Site := [first,middle,last]

def fixedPairs : CNF Nat := pairRows (4,5) ++ pairRows (6,7) ++ pairRows (8,9)
def outside (opp : Bool) : CNF Nat := fixedPairs ++ (if opp then pairRows (0,3) else Overlap.link 0 3)
def source (opp : Bool) : CNF Nat := outside opp ++ Overlap.packetBank sites

private def input (opp : Bool) : Base := (outside opp,locate sites)
private def backend (opp : Bool) : Plan := plan (frame (input opp),(input opp).2)

private def interior (opp : Bool) (l : Literal Nat) : List Nat :=
  if l.1 == 20 then
    (if l.2 then [] else [0,1]) ++ (if l.2 == opp then [3] else [])
  else if l.1 == 23 then
    (if l.2 then [] else [1,2]) ++ (if opp then [3] else [])
  else
    (if l.2 then [] else [2,3]) ++ (if l.2 == opp then [0] else [])

private def portsAt (l : Literal Nat) (other : Bool) (g : Nat) : List Nat :=
  if (if l.1 == g then l.2 else other) then [g,g+1,g+2] else []

private def witness (opp : Bool) (l : Literal Nat) (other : Bool) (v : Nat) : Bool :=
  (interior opp l ++ [5,7,9] ++ portsAt l other 20 ++ portsAt l other 23 ++ portsAt l other 26).contains v

private theorem model_profiles (opp : Bool) : Profiles (backend opp) := by
  have okay : ∀ l ∈ (backend opp).1.2,
      (one (backend opp) l).eval (witness opp l false) = true ∧
      (one (backend opp) l).eval (witness opp l true) = true := by
    cases opp <;> decide +kernel
  have separate : ∀ l ∈ (backend opp).1.2,∀ m ∈ (backend opp).1.2,
      m = l ∨ witness opp l false m.1 ≠ m.2 ∨ witness opp l true m.1 ≠ m.2 := by
    cases opp <;> decide +kernel
  constructor
  · intro l live
    exact ⟨witness opp l false,(okay l live).1⟩
  · intro l live m on distinct
    rcases (separate l live m on).resolve_left distinct with lo | hi
    · exact ⟨witness opp l false,(okay l live).1,lo⟩
    · exact ⟨witness opp l true,(okay l live).2,hi⟩

theorem all_single_phase_trials_live (opp : Bool) :
    ∀ l ∈ (backend opp).1.2,(Feedback.Cofactor.explore (backend opp,l)).2 = true :=
  fun _ used => Feedback.Cofactor.Saturation.Isolated.every_trial_feasible (plan_binary _) (model_profiles opp) used

theorem old_fixed_point_is_tautological (opp : Bool) (a : Nat → Bool) :
    (saturate (backend opp)).eval a = true :=
  Feedback.Cofactor.Saturation.Isolated.saturated_rows_publicly_true (plan_binary _) (model_profiles opp) a

theorem old_binary_still_feasible (opp : Bool) :
    ((backend opp).1.1 ++ saturate (backend opp)).Satisfiable := by
  have key : (20,false) ∈ (backend opp).1.2 := by cases opp <;> decide +kernel
  obtain ⟨a,model⟩ := (model_profiles opp).live (20,false) key
  have sub : (backend opp).1.1 ⊆ one (backend opp) (20,false) := by
    intro r used
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ used))
  have base := Feedback.Cofactor.Saturation.model_of_subset sub model
  exact ⟨a,by simp [CNF.eval_append,base,old_fixed_point_is_tautological opp a]⟩

private theorem eval_append_bank {opp : Bool} {a : Nat → Bool} (m : (source opp).eval a = true) :
    (outside opp).eval a = true ∧ ∀ s ∈ sites,(packet s).eval a = true := by
  simpa only [source,Overlap.packetBank,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff] using m

private theorem pair_width {u v : Nat} {r : Clause Nat} (h : r ∈ pairRows (u,v)) : r.length ≤ 2 := by
  simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact Nat.le_refl 2

private theorem neq_of_rows {f : CNF Nat} {a : Nat → Bool} {u v : Nat}
    (inc : pairRows (u,v) ⊆ f) (model : f.eval a = true) : a u ≠ a v :=
  (pairRows_exact a u v).mp (Feedback.Cofactor.Saturation.model_of_subset inc model)

private theorem infer_equal {s : Site} {t : Split} {a : Nat → Bool}
    (split : t ∈ splits s) (pair : a t.1 ≠ a t.2.1) (held : (packet s).eval a = true) :
    a t.2.2.1 = a t.2.2.2 := by
  have ports := ((packet_pairs s a).mp held).1
  have both := (reduced_exact a (anchor s) t).mp
    ((replacement_exact split rfl ports pair).mpr held)
  cases h : a (anchor s) <;>
    cases l : a t.2.2.1 <;> cases r : a t.2.2.2 <;> simp_all

theorem opposed_chain_unsatisfiable : ¬(source true).Satisfiable := by
  rintro ⟨a,held⟩
  obtain ⟨ext,packets⟩ := eval_append_bank held
  have h1 : pairRows (4,5) ⊆ outside true := by decide +kernel
  have h2 : pairRows (6,7) ⊆ outside true := by decide +kernel
  have h3 : pairRows (8,9) ⊆ outside true := by decide +kernel
  have he : pairRows (0,3) ⊆ outside true := by decide +kernel
  have xy : a 0 = a 1 := infer_equal (s := first) (t := (4,5,0,1))
    (by decide +kernel) (neq_of_rows h1 ext) (packets first (by decide +kernel))
  have yz : a 1 = a 2 := infer_equal (s := middle) (t := (6,7,1,2))
    (by decide +kernel) (neq_of_rows h2 ext) (packets middle (by decide +kernel))
  have zw : a 2 = a 3 := infer_equal (s := last) (t := (8,9,2,3))
    (by decide +kernel) (neq_of_rows h3 ext) (packets last (by decide +kernel))
  exact (neq_of_rows he ext) (xy.trans (yz.trans zw))

theorem agreeing_chain_satisfiable : (source false).Satisfiable :=
  ⟨fun v => [5,7,9,20,21,22,23,24,25,26,27,28].contains v,by decide +kernel⟩

private theorem outside_width (opp : Bool) : ∀ r ∈ outside opp,r.length ≤ 2 := by
  cases opp <;> decide +kernel

private theorem covered_sites (opp : Bool) :
    ∀ p ∈ (input opp).2,∃ s ∈ splits p.1,∀ r ∈ pairRows (s.1,s.2.1),r ∈ outside opp := by
  cases opp <;> decide +kernel

private theorem proved_from_rows {q : Base} {p : Located} {s : Split}
    (shape : s ∈ splits p.1) (rows : pairRows (s.1,s.2.1) ⊆ q.1) :
    (choose (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p)).isSome = true := by
  let base := HornHull.binaryPart (frame q)
  have inc : pairRows (s.1,s.2.1) ⊆ base := by
    intro r hr
    exact List.mem_filter.mpr ⟨List.mem_append_left _ (rows hr),decide_eq_true (pair_width hr)⟩
  have good := (opposite_exact (Obstruction.binary_width (frame q)) s.1 s.2.1).mpr
    (fun _ model => neq_of_rows inc model)
  exact choose_covered (q := (GuardImplicationTable.build base,p)) shape good

attribute [local irreducible] compile choose GuardImplicationTable.build in
theorem compiled_binary (opp : Bool) : ∀ r ∈ compile (input opp),r.length ≤ 2 := by
  apply compile_binary (q := input opp) (outside_width opp)
  intro p used
  obtain ⟨s,shape,rows⟩ := covered_sites opp p used
  exact proved_from_rows (q := input opp) (p := p) (s := s) shape rows

theorem compiled_source_exact (opp : Bool) : (compile (input opp)).Satisfiable ↔ (source opp).Satisfiable := by
  apply exists_congr
  intro a
  exact (compile_exact (outside opp) sites a).trans
    (by simp only [source,Overlap.packetBank,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff])

attribute [local irreducible] compile TwoSAT.solve in
theorem both_decided :
    decidePrepared (compile (input true)) = some false ∧ decidePrepared (compile (input false)) = some true := by
  have denied : TwoSAT.solve (compile (input true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact opposed_chain_unsatisfiable ((compiled_source_exact true).mp ((TwoSAT.solve_eq_true_iff _).mp yes).2)
  have accepted : TwoSAT.solve (compile (input false)) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨compiled_binary false,(compiled_source_exact false).mpr agreeing_chain_satisfiable⟩
  exact ⟨(decidePrepared_binary (compiled_binary true)).trans (congrArg some denied),
    (decidePrepared_binary (compiled_binary false)).trans (congrArg some accepted)⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Controls
