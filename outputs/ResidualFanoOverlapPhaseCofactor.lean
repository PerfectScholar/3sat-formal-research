import ResidualFanoOverlapPhaseFeedbackNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor

open Cslib.Logic.PL Cslib.Complexity
open Projection (packet)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxHeartbeats 2100000

abbrev Query := Plan × Literal Nat
abbrev Result := Clause Nat × Bool

def plant (q : Query) : Plan := ((q.1.1.1 ++ [[q.2]],q.1.1.2),q.1.2)

def tested (q : Query) : CNF Nat := basis (plant q) (close (plant q))

def explore (q : Query) : Result :=
  let p := plant q
  let marks := close p
  (marks,TwoSAT.solve (basis p marks))

def emit (q : Literal Nat × Result) : CNF Nat :=
  if q.2.2 then q.2.1.map (fun m => [q.1.negate,m]) else [[q.1.negate]]

def trial (q : Query) : CNF Nat := emit (q.2,explore q)

def learn (p : Plan) : CNF Nat := p.1.2.flatMap fun l => trial (p,l)

def augment (q : Base) : Base := (q.1 ++ learn (plan (frame q,q.2)),q.2)

def resolve (q : Base) : CNF Nat := Feedback.resolve (augment q)

def prepare (f : CNF Nat) : CNF Nat :=
  let sites := catalog f
  resolve (exterior (f,sites),locate sites)

def solve (f : CNF Nat) : Option Bool := decideSubstituted (prepare f)

theorem plant_binary {p : Plan} (binary : Binary p) (l : Literal Nat) : Binary (plant (p,l)) := by
  refine ⟨?_,binary.2⟩
  intro r seen
  rcases List.mem_append.mp seen with old | seed
  · exact binary.1 r old
  · obtain rfl := List.mem_singleton.mp seed
    exact Nat.le_succ 1

theorem tested_binary {p : Plan} (binary : Binary p) (l : Literal Nat) :
    ∀ r ∈ tested (p,l),r.length ≤ 2 := basis_binary (plant_binary binary l) _

theorem explore_feasible {p : Plan} (binary : Binary p) (l : Literal Nat) :
    (explore (p,l)).2 = true ↔ (tested (p,l)).Satisfiable :=
  (TwoSAT.solve_eq_true_iff _).trans (and_iff_right (tested_binary binary l))

theorem explored_forced {p : Plan} (binary : Binary p) {l m : Literal Nat} (key : m ∈ p.1.2) :
    m ∈ (explore (p,l)).1 ↔ ∀ a, (tested (p,l)).eval a = true → a m.1 = m.2 :=
  closed_forced (plant_binary binary l) key

theorem trial_width {q : Query} {r : Clause Nat} (found : r ∈ trial q) : r.length ≤ 2 := by
  unfold trial emit at found
  split at found
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp found
    exact Nat.le_refl 2
  · obtain rfl := List.mem_singleton.mp found
    exact Nat.le_succ 1

theorem learn_width {p : Plan} {r : Clause Nat} (found : r ∈ learn p) : r.length ≤ 2 := by
  obtain ⟨_,_,hr⟩ := List.mem_flatMap.mp found
  exact trial_width hr

theorem trial_count (q : Query) : (trial q).length ≤ q.1.1.2.length + 1 := by
  unfold trial emit
  split
  · rw [List.length_map]
    exact Nat.le_succ_of_le (close_bounded (plant q)).length_le
  · simp

theorem learn_count (p : Plan) : (learn p).length ≤ p.1.2.length * (p.1.2.length + 1) := by
  unfold learn
  have count (keys : Clause Nat) : (keys.flatMap (fun l => trial (p,l))).length ≤
      keys.length * (p.1.2.length + 1) := by
    induction keys with
    | nil => simp
    | cons l ls ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have bound := trial_count (p,l)
      change (trial (p,l)).length ≤ p.1.2.length + 1 at bound
      omega
  exact count _

private theorem plant_plan (q : Base) (l : Literal Nat) :
    plant (plan q,l) = plan (q.1 ++ [[l]],q.2) := by
  simp [plant,plan,HornHull.binaryPart,HornHull.isBinary,List.filter_append]

theorem tested_sound {q : Base} {l : Literal Nat} {a : Nat → Bool}
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true)
    (pin : l.eval a = true) : (tested (plan q,l)).eval a = true := by
  change (basis (plant (plan q,l)) (close (plant (plan q,l)))).eval a = true
  rw [plant_plan]
  have withPin : (q.1 ++ [[l]]).eval a = true := by
    simpa [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil] using And.intro base pin
  exact basis_sound withPin ties models (close_sound withPin ties models)

theorem trial_sound {q : Base} {l : Literal Nat} {a : Nat → Bool}
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) : (trial (plan q,l)).eval a = true := by
  unfold trial emit
  by_cases yes : (explore (plan q,l)).2 = true
  · simp only [yes,ite_true,CNF.eval_eq_true_iff,List.forall_mem_map]
    intro m hm
    cases guard : l.eval a with
    | false => simp [Clause.eval_cons,Clause.eval_nil,guard]
    | true =>
      have survives := tested_sound base ties models guard
      have value := (closed_forced (plant_binary (plan_binary q) l)
        ((close_bounded (plant (plan q,l))).subset hm)).mp hm a survives
      have mark : m.eval a = true := (Literal.eval_eq_true_iff ..).mpr value
      simp [Clause.eval_cons,Clause.eval_nil,mark]
  · have guard : l.eval a = false := by
      apply Bool.eq_false_iff.mpr
      intro pin
      exact yes ((explore_feasible (plan_binary q) l).mpr ⟨a,tested_sound base ties models pin⟩)
    simp [yes,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,guard]

theorem learn_sound {q : Base} {a : Nat → Bool}
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) : (learn (plan q)).eval a = true :=
  (CNF.eval_flatMap_eq_true_iff ..).mpr (fun _ _ => trial_sound base ties models)

theorem resolve_exact (outer : CNF Nat) (ss : List Site) (a : Nat → Bool) :
    (resolve (outer,locate ss)).eval a = true ↔ outer.eval a = true ∧ ∀ s ∈ ss,(packet s).eval a = true := by
  change (Feedback.resolve (outer ++ learn (plan (frame (outer,locate ss),locate ss)),locate ss)).eval a = true ↔ _
  rw [Feedback.resolve_exact,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨outside,_⟩,packets⟩
    exact ⟨outside,packets⟩
  · rintro ⟨outside,packets⟩
    exact ⟨⟨outside,learn_sound (good_frame outside packets)
      (fun _ seen => (located_sound seen packets).symm)
      (fun p seen => packets p.1 (located_iff.mp seen).1)⟩,packets⟩

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (resolve_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decideSubstituted_exact hit).trans (prepare_sat f)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor
