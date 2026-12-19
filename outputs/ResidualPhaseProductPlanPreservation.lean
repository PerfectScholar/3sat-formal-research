import ResidualPhaseProductPlanDecision

namespace CanonicalResidual.ProjectionWidth.ProductPlan

open Cslib.Logic.PL Cslib.Complexity
open ProductZone (Entry board chooseAnswer)
open SharedProduct (Prepared shorten pinned binary binary_spec)

private theorem implies_congr {f g u v : CNF Nat}
    (hf : ∀ r ∈ f, r.length ≤ 2) (hg : ∀ r ∈ g, r.length ≤ 2)
    (same : ∀ a, f.eval a = g.eval a) (target : ∀ a, u.eval a = v.eval a) :
    JointPivot.implies (f,u) = JointPivot.implies (g,v) := by
  rw [Bool.eq_iff_iff,JointPivot.implies_spec _ _ hf,JointPivot.implies_spec _ _ hg]
  simp only [same,target]

private theorem width_add_unit {f : CNF Nat} (shape : ∀ r ∈ f, r.length ≤ 2) (l : Literal Nat) :
    ∀ r ∈ f ++ [[l]], r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact shape r old
  · cases List.mem_singleton.mp new
    exact (show (1 : Nat) ≤ 2 by decide)

private theorem shorten_congr {f g : CNF Nat}
    (hf : ∀ r ∈ f, r.length ≤ 2) (hg : ∀ r ∈ g, r.length ≤ 2)
    (same : ∀ a, f.eval a = g.eval a) (r : Clause Nat) :
    shorten f r = shorten g r := by
  have direct := implies_congr (u := [r]) (v := [r]) hf hg same (fun _ => rfl)
  have bits (l : Literal Nat) : SharedProduct.cut f r l = SharedProduct.cut g r l :=
    implies_congr (width_add_unit hf l) (width_add_unit hg l)
      (fun a => by simp only [CNF.eval_append,same]) (fun _ => rfl)
  have pick : r.find? (SharedProduct.cut f r) = r.find? (SharedProduct.cut g r) :=
    List.find?_congr (fun l _ => bits l)
  simp only [shorten,direct,pick]

private theorem binary_finish_congr {f g : CNF Nat} (width : binary f = binary g)
    (same : ∀ a, f.eval a = g.eval a) : SharedProduct.decideBinary f = SharedProduct.decideBinary g := by
  unfold SharedProduct.decideBinary
  rw [← width]
  split
  · rename_i small
    have h : TwoSAT.solve f = TwoSAT.solve g := by
      rw [Bool.eq_iff_iff,TwoSAT.solve_eq_true_iff_mem,TwoSAT.solve_eq_true_iff_mem,
        mem_TwoSAT,mem_TwoSAT,and_iff_right ((binary_spec f).mp small),
        and_iff_right ((binary_spec g).mp (width ▸ small))]
      simp only [CNF.Satisfiable,same]
    rw [h]
  · rfl

/-- The concrete local probe, including its unknown cases, is invariant when
    the target clause is replaced by a clause with the same Boolean evaluation. -/
theorem local_test_congr {c t : CNF Nat} (shape : ∀ r ∈ c, r.length ≤ 2)
    {x y : Clause Nat} (target : ∀ a, x.eval a = y.eval a) :
    SharedProduct.probe ((c,t),x) = SharedProduct.probe ((c,t),y) := by
  let q : SharedProduct.Check := ((c,t),x)
  let r : SharedProduct.Check := ((c,t),y)
  have same : ∀ a, (pinned q).eval a = (pinned r).eval a := by
    intro a
    change (c ++ AffineCertificate.assumptions x).eval a = (c ++ AffineCertificate.assumptions y).eval a
    have assumps : (AffineCertificate.assumptions x).eval a = (AffineCertificate.assumptions y).eval a := by
      rw [Bool.eq_iff_iff,SharedProduct.assumptions_exact,SharedProduct.assumptions_exact,target]
    simp only [CNF.eval_append,assumps]
  have hq := SharedProduct.pinned_binary (q := q) shape
  have hr := SharedProduct.pinned_binary (q := r) shape
  have simplified : SharedProduct.refineRows (pinned q) t = SharedProduct.refineRows (pinned r) t := by
    unfold SharedProduct.refineRows
    exact congrArg (List.flatMap · t) (funext (shorten_congr hq hr same))
  have querySame : ∀ a, (SharedProduct.query q).eval a = (SharedProduct.query r).eval a := by
    intro a
    change (pinned q ++ SharedProduct.refineRows (pinned q) t).eval a =
      (pinned r ++ SharedProduct.refineRows (pinned r) t).eval a
    simp only [CNF.eval_append,same,simplified]
  have width : binary (SharedProduct.query q) = binary (SharedProduct.query r) := by
    rw [Bool.eq_iff_iff,binary_spec,binary_spec]
    change (∀ s ∈ pinned q ++ SharedProduct.refineRows (pinned q) t, s.length ≤ 2) ↔
      ∀ s ∈ pinned r ++ SharedProduct.refineRows (pinned r) t, s.length ≤ 2
    rw [simplified]
    refine ⟨fun all s hs => (List.mem_append.mp hs).elim (hr s) (fun h => all s (List.mem_append_right _ h)),
      fun all s hs => (List.mem_append.mp hs).elim (hq s) (fun h => all s (List.mem_append_right _ h))⟩
  have easy : JointPivot.implies (c,[x]) = JointPivot.implies (c,[y]) :=
    implies_congr shape shape (fun _ => rfl) (fun a => by simp [CNF.eval_cons,target])
  change (if JointPivot.implies (c,[x]) then some true else SharedProduct.decideBinary (SharedProduct.query q)) =
    (if JointPivot.implies (c,[y]) then some true else SharedProduct.decideBinary (SharedProduct.query r))
  rw [easy,binary_finish_congr width querySame]

theorem normalized_trial_eq {e : Entry} (shape : ∀ r ∈ e.2.1, r.length ≤ 2) (r : Clause Nat) :
    trial (e,pins e r) = ProductZone.localProbe r e :=
  local_test_congr shape (pins_eval e r)

theorem chooseAnswer_preserves {α : Type} {xs : List α} {old new : α → Option Bool}
    {preferred b : Bool} (preserves : ∀ x ∈ xs, ∀ t, old x = some t → new x = some t)
    (done : chooseAnswer preferred (xs.map old) = some b) :
    chooseAnswer preferred (xs.map new) = some b := by
  by_cases yes : (xs.map old).contains (some preferred) = true
  · obtain ⟨x,hx,oldHit⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    have newHit := preserves x hx _ oldHit
    have found : (xs.map new).contains (some preferred) = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,newHit⟩)
    rw [chooseAnswer,ite_eq_left found]
    simpa only [chooseAnswer,ite_eq_left yes] using done
  · by_cases unknown : (xs.map old).contains none = true
    · rw [chooseAnswer,ite_eq_right yes,ite_eq_left unknown] at done
      contradiction
    · have eq : xs.map new = xs.map old := by
        apply List.map_congr_left
        intro x hx
        cases ran : old x with
        | none =>
          exact (unknown (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,ran⟩))).elim
        | some t => exact preserves x hx t ran
      rwa [eq]

theorem probe_preserves {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) {r : Clause Nat}
    (used : r ∈ d.2.2) {b : Bool} (done : ProductZone.probeBoard (board d) r = some b) :
    probe (stage (board d) d.2.2) r = some b := by
  by_cases ok : Unate.consistent r = true
  · have all (e : Entry) (he : e ∈ ProductZone.affected (board d) r) (t : Bool)
        (hit : ProductZone.localProbe r e = some t) :
        reuse (stage (board d) d.2.2).2 (e,pins e r) = some t := by
      have bounds := ProductZone.local_binary shape (ProductZone.affected_spec.mp he).1
      have listed := schedule_mem.mpr ⟨r,used,request_mem ok he⟩
      apply reuse_keeps_trial (stage_certified shape d.2.2) listed
      rwa [normalized_trial_eq bounds]
    simp only [ProductZone.probeBoard,ok,ite_true,ProductZone.localAnswers] at done
    simp only [probe,ok,ite_true,answers,stage,requests,List.map_map]
    exact chooseAnswer_preserves all done
  · simpa [probe,ProductZone.probeBoard,ok] using done

theorem run_preserves {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) {b : Bool}
    (done : ProductZone.run d = some b) : run d = some b :=
  chooseAnswer_preserves (fun _ hr _ hit => probe_preserves shape hr hit) done

theorem recognize_preserves {p : Unate.Phases} {b : Bool}
    (done : ProductZone.recognize p = some b) : recognize p = some b := by
  by_cases small : Mixed.binary p = true
  · by_cases sat : ProductZone.solvable p = true
    · have shape := SharedProduct.context_binary ((Mixed.binary_spec p).mp small)
      simp only [ProductZone.recognize,small,sat,ite_true] at done
      simp only [recognize,small,sat,ite_true]
      exact run_preserves shape done
    · simpa [recognize,ProductZone.recognize,small,sat] using done
  · simp [ProductZone.recognize,small] at done

end CanonicalResidual.ProjectionWidth.ProductPlan

#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.normalized_trial_eq
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.run_preserves
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.recognize_preserves
