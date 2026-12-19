import ResidualFanoOverlapScopedBinaryNative
import ResidualFanoOverlapScopedBinaryBarrier

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
open BoundaryStates (MajorityClosed majority)
open GuardedCoreProjection (Projects)
open SemanticJointPivot (Binary)
open Feedback (Base good_frame)
open Projection (packet equations triangles)

set_option maxHeartbeats 1550000
set_option maxRecDepth 6000

def site : Site := ((0,1,2),3,5,6,7)

def exteriorRows (extra : Bool) : CNF Nat :=
  Overlap.link 0 1 ++ if extra then Overlap.link 1 2 else []

private def fixture (extra : Bool) : Base := (exteriorRows extra,locate [site])
private def p : Located := (site,5)
private def context (extra : Bool) : CNF Nat := HornHull.binaryPart (frame (fixture extra))
private def request (extra : Bool) : CNF Nat × Located := (context extra,p)

private theorem locations : locate [site] = [p] := by decide +kernel
private theorem p_in (extra : Bool) : p ∈ (fixture extra).2 := by
  change p ∈ locate [site]
  rw [locations]
  exact List.mem_cons_self

private theorem frame_width (extra : Bool) : Binary (frame (fixture extra)) := by
  cases extra <;> decide +kernel

private theorem exterior_width (extra : Bool) : Binary (exteriorRows extra) := by
  cases extra <;> decide +kernel

private theorem context_eq (extra : Bool) : context extra = frame (fixture extra) :=
  List.filter_eq_self.mpr (fun r h => decide_eq_true (frame_width extra r h))

private theorem context_width (extra : Bool) : Binary (context extra) :=
  Obstruction.binary_width _

private theorem projection_source (extra : Bool) (a : Nat → Bool) :
    Boundary.Wide.Projection (query (request extra)) a ↔
      Projects (frame (fixture extra) ++ packet site) (scope p) a := by
  constructor
  · rintro ⟨t,binary,phases,same⟩
    change (context extra).eval t = true at binary
    have frameModel : (frame (fixture extra)).eval t = true := by rwa [← context_eq extra]
    have full : (packet site).eval t = true :=
      (projection_on_frame (p_in extra) frameModel).mp ⟨t,binary,phases,fun _ _ => rfl⟩
    exact ⟨t,(by simp only [CNF.eval_append,Bool.and_eq_true]; exact ⟨frameModel,full⟩),same⟩
  · rintro ⟨t,good,same⟩
    rw [CNF.eval_append,Bool.and_eq_true] at good
    have encoded := (projection_on_frame (p_in extra) good.1).mpr good.2
    exact (projection_agrees (query (request extra)) same).mp encoded

private theorem same_first_three {a : Nat → Bool} (a01 : a 0 = a 1) (a12 : a 1 = a 2)
    (ports : (equations site).eval a = true) : (packet site).eval a = true ↔ a 5 ≠ a 0 := by
  rw [packet_pairs,ports]
  simp only [true_and,triangles,site,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,anchor]
  rw [a01,a12]
  constructor
  · intro pair
    exact fun bad => pair.1.elim (fun neq => neq bad.symm) (fun neq => neq bad.symm)
  · intro neq
    simp [Ne.symm neq]

private def localBinary : CNF Nat := exteriorRows true ++ OppositePair.pairRows (5,0)

private theorem local_width : Binary localBinary := by decide +kernel

private theorem equalities {a : Nat → Bool} (model : (exteriorRows true).eval a = true) :
    a 0 = a 1 ∧ a 1 = a 2 := by
  change (Overlap.link 0 1 ++ Overlap.link 1 2).eval a = true at model
  rw [CNF.eval_append,Bool.and_eq_true,Overlap.link_exact,Overlap.link_exact] at model
  exact model

private theorem exterior_of_frame {a : Nat → Bool} {extra : Bool} (h : (frame (fixture extra)).eval a = true) :
    (exteriorRows extra).eval a = true := by
  change (exteriorRows extra ++ (locate [site]).flatMap tie).eval a = true at h
  rw [CNF.eval_append,Bool.and_eq_true] at h
  exact h.1

private theorem local_exact (a : Nat → Bool) :
    localBinary.eval a = true ↔ Boundary.Wide.Projection (query (request true)) a := by
  rw [projection_source]
  constructor
  · intro held
    have values : (exteriorRows true).eval a = true ∧ a 5 ≠ a 0 := by
      simpa only [localBinary,CNF.eval_append,Bool.and_eq_true,OppositePair.pairRows_exact] using held
    let t (v : Nat) := if v == 6 || v == 7 then a 5 else a v
    have touched : ∀ v ∈ scope p,t v = a v := by
      intro v used
      change v ∈ ([5,0,1,2,3] : List Nat) at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl | rfl | rfl <;> rfl
    have covered : (exteriorRows true).vars ⊆ scope p := by decide +kernel
    have tExt : (exteriorRows true).eval t = true :=
      (CNF.eval_congr (fun _ h => touched _ (covered h))).trans values.1
    obtain ⟨eq₁,eq₂⟩ := equalities tExt
    have ports : (equations site).eval t = true :=
      (Projection.equations_exact site t).mpr ⟨rfl,rfl⟩
    have packetModel := (same_first_three eq₁ eq₂ ports).mpr values.2
    have retained : (frame (fixture true)).eval t = true := good_frame tExt
      (fun s hs => (List.mem_singleton.mp hs).symm ▸ packetModel)
    exact ⟨t,(by simp only [CNF.eval_append,Bool.and_eq_true]; exact ⟨retained,packetModel⟩),touched⟩
  · rintro ⟨t,held,same⟩
    rw [CNF.eval_append,Bool.and_eq_true] at held
    have ext := exterior_of_frame held.1
    obtain ⟨eq₁,eq₂⟩ := equalities ext
    have ports := (frame_has_tie held.1 (p_in true)).2
    have diff := (same_first_three eq₁ eq₂ ports).mp held.2
    have short : (OppositePair.pairRows (5,0)).eval t = true := (OppositePair.pairRows_exact t _ _).mpr diff
    have tModel : localBinary.eval t = true := by
      simp only [localBinary,CNF.eval_append,Bool.and_eq_true]
      exact ⟨ext,short⟩
    have names : localBinary.vars ⊆ scope p := by decide +kernel
    exact (CNF.eval_congr (fun _ h => same _ (names h))).symm.trans tModel

theorem third_equal_accepts : (inspect (request true)).isSome = true :=
  (inspect_iff_binary (context_width true)).mpr ⟨localBinary,local_width,local_exact⟩

private def a : Nat → Bool := fun v => [2,5,6,7].contains v
private def b : Nat → Bool := fun v => [3,5,6,7].contains v
private def c : Nat → Bool := fun v => [0,1,2,3].contains v
private def median : Nat → Bool := fun v => majority (a v) (b v) (c v)

theorem two_equal_majority_counterexample :
    Boundary.Wide.Projection (query (request false)) a ∧
      Boundary.Wide.Projection (query (request false)) b ∧
      Boundary.Wide.Projection (query (request false)) c ∧
      ¬ Boundary.Wide.Projection (query (request false)) median := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (projection_on_frame (p_in false) (a := a) (by decide +kernel)).mpr (by decide +kernel)
  · exact (projection_on_frame (p_in false) (a := b) (by decide +kernel)).mpr (by decide +kernel)
  · exact (projection_on_frame (p_in false) (a := c) (by decide +kernel)).mpr (by decide +kernel)
  · intro candidate
    have would : (packet site).eval median = true :=
      (projection_on_frame (p_in false) (a := median) (by decide +kernel)).mp candidate
    have failed : (packet site).eval median = false := by decide +kernel
    rw [failed] at would
    contradiction

theorem two_equal_declines : inspect (request false) = none := by
  cases result : inspect (request false) with
  | none => rfl
  | some g =>
    have accepted : (inspect (request false)).isSome = true := by rw [result]; rfl
    have closed := (inspect_iff_majority (context_width false)).mp accepted
    obtain ⟨pa,pb,pc,bad⟩ := two_equal_majority_counterexample
    exact (bad (closed a b c pa pb pc)).elim

theorem two_equal_no_auxiliary (g : CNF Nat) (short : Binary g) :
    ¬ ∀ a, Projects g (scope p) a ↔ Boundary.Wide.Projection (query (request false)) a :=
  no_auxiliary_when_declined (context_width false) two_equal_declines short

open OppositePair.Closure in
theorem old_opposite_closure_empty (extra : Bool) :
    close (setup (fixture extra)) = [] := by
  have base : (frame (fixture extra)).eval (fun _ => false) = true := by cases extra <;> decide +kernel
  have falls : OppositePair.Closure.step (setup (fixture extra)) [] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e known
    have test := (step_mem.mp known).2.resolve_left List.not_mem_nil
    have base' : (HornHull.binaryPart (current ((setup (fixture extra)).1,[]))).eval
        (fun _ => false) = true := by
      have agrees : (context extra).eval (fun _ => false) = true := by rwa [context_eq extra]
      simpa only [setup,current,facts,List.flatMap_nil,List.append_nil,context] using agrees
    exact (admits_exact e).mp test (fun _ => false) base' rfl
  exact List.eq_nil_iff_forall_not_mem.mpr (fun _ h => List.not_mem_nil (close_least falls h))

theorem positive_binary : Binary (compile (fixture true)) := by
  apply compile_binary (q := fixture true) (exterior_width true)
  intro loc on
  change loc ∈ locate [site] at on
  rw [locations] at on
  obtain rfl := List.mem_singleton.mp on
  exact third_equal_accepts

attribute [local irreducible] compile TwoSAT.solve in
theorem positive_decided : decidePrepared (compile (fixture true)) = some true := by
  let w : Nat → Bool := fun v => [5,6,7].contains v
  have model : (compile (fixture true)).eval w = true :=
    (compile_exact (exteriorRows true) [site] w).mpr ⟨by decide +kernel,by decide +kernel⟩
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨positive_binary,w,model⟩
  exact (decidePrepared_binary positive_binary).trans (congrArg some yes)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary.Controls
