import ResidualFanoOverlapPhaseCofactorSaturation

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation

open Cslib.Logic.PL
open Projection (packet)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxHeartbeats 1950000

def augment (q : Base) : Base := (q.1 ++ saturate (plan (frame q,q.2)),q.2)

def resolve (q : Base) : CNF Nat := Feedback.resolve (augment q)

def prepare (f : CNF Nat) : CNF Nat :=
  let ss := catalog f
  resolve (exterior (f,ss),locate ss)

def solve (f : CNF Nat) : Option Bool := decideSubstituted (prepare f)

theorem discover_sound {q : Base} {a : Nat → Bool}
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) : (discover (plan q)).eval a = true := by
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro l _
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r found
  rcases emission_mem.mp found with ⟨rejected,rfl⟩ | ⟨m,known,rfl⟩
  · have pinOff : l.eval a = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have accepted := (explore_feasible (plan_binary q) l).mpr ⟨a,tested_sound base ties models yes⟩
      rw [rejected] at accepted
      contradiction
    simp [Clause.eval_cons,Clause.eval_nil,pinOff]
  · cases pin : l.eval a with
    | false => simp [Clause.eval_cons,Clause.eval_nil,pin]
    | true =>
      have inside := (close_bounded (plant (plan q,l))).subset known
      have word := tested_sound base ties models pin
      have value := (explored_forced (plan_binary q) inside).mp known a word
      have ok : m.eval a = true := (Literal.eval_eq_true_iff ..).mpr value
      simp [Clause.eval_cons,Clause.eval_nil,ok]

private theorem extend_plan (q : Base) {s : State} (short : ∀ r ∈ s,r.length ≤ 2) :
    extend (plan q,s) = plan (q.1 ++ s,q.2) := by
  have retained : s.filter HornHull.isBinary = s :=
    List.filter_eq_self.mpr (fun r seen => decide_eq_true (short r seen))
  simp only [extend,plan,HornHull.binaryPart,List.filter_append,retained]

theorem tick_sound {q : Base} {s : State} {a : Nat → Bool} (inside : s ⊆ inventory (plan q).1.2)
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) (holds : s.eval a = true) :
    (tick (setup (plan q)) s).eval a = true := by
  have short : ∀ r ∈ s,r.length ≤ 2 := fun _ h => candidate_width (inside h)
  have current : (q.1 ++ s).eval a = true := by simp [CNF.eval_append,base,holds]
  have learned : (discover (extend (plan q,s))).eval a = true := by
    rw [extend_plan q short]
    exact discover_sound current ties models
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases (tick_mem.mp used).2 with existing | added
  · exact (CNF.eval_eq_true_iff ..).mp holds r existing
  · exact (CNF.eval_eq_true_iff ..).mp learned r added

theorem saturate_sound {q : Base} {a : Nat → Bool}
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) : (saturate (plan q)).eval a = true := by
  have h (n : Nat) : ((tick (setup (plan q)))^[n] []).eval a = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact tick_sound (iterate_bounded (setup (plan q)) n).subset base ties models ih
  exact h _

theorem resolve_exact (outer : CNF Nat) (ss : List Site) (a : Nat → Bool) :
    (resolve (outer,locate ss)).eval a = true ↔ outer.eval a = true ∧ ∀ s ∈ ss,(packet s).eval a = true := by
  change (Feedback.resolve (outer ++ saturate (plan (frame (outer,locate ss),locate ss)),locate ss)).eval a = true ↔ _
  rw [Feedback.resolve_exact,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨outside,_⟩,packets⟩
    exact ⟨outside,packets⟩
  · rintro ⟨outside,packets⟩
    exact ⟨⟨outside,saturate_sound (good_frame outside packets)
      (fun _ used => (located_sound used packets).symm)
      (fun p used => packets p.1 (located_iff.mp used).1)⟩,packets⟩

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (resolve_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decideSubstituted_exact hit).trans (prepare_sat f)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation
