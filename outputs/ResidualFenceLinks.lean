import ResidualGuardCanonical

/-! Identify candidate auxiliary domains by the link graph of a variable. -/
namespace CanonicalResidual.FenceLinks

open Cslib.Logic.PL AutarkyWidth DistinctSupports

def linked (f : CNF Nat) (h v w : Nat) : Bool :=
  f.any fun r => CommonPivot.touches h r && CommonPivot.touches v r && CommonPivot.touches w r

theorem linked_iff (f : CNF Nat) (h v w : Nat) :
    linked f h v w = true ↔ ∃ r ∈ f, h ∈ support r ∧ v ∈ support r ∧ w ∈ support r := by
  simp only [linked, List.any_eq_true, Bool.and_eq_true, Bool.and_assoc,
    CommonPivot.touches_iff, support_mem]

def adjacentOrSame (f : CNF Nat) (h v w : Nat) : Bool :=
  w == h || w == v || linked f h v w

def candidate (f : CNF Nat) (h : Nat) : List Nat :=
  f.distinctVars.filter fun v => v == h || f.distinctVars.all (adjacentOrSame f h v)

theorem mem_candidate {f : CNF Nat} {h v : Nat} :
    v ∈ candidate f h ↔ v ∈ f.vars ∧
      (v = h ∨ ∀ w ∈ f.vars, w = h ∨ w = v ∨ linked f h v w = true) := by
  simp [candidate, adjacentOrSame, CNF.mem_distinctVars, List.all_eq_true, or_assoc]

abbrev Plan := List Nat × (Nat × Bool)

def proposed (f : CNF Nat) (h : Nat) : List Plan :=
  [(candidate f h, h, false), (candidate f h, h, true)]

def proposedPlans (f : CNF Nat) : List Plan := f.distinctVars.flatMap (proposed f)

def value (f : CNF Nat) (p : Plan) (v : Nat) : Bool :=
  GuardDiscovery.offer f p.2.1 p.2.2 v

def pays (f : CNF Nat) (p : Plan) (r : Clause Nat) : Bool :=
  r.any fun l => p.1.contains l.1 && (value f p l.1 == l.2)

def check (f : CNF Nat) (p : Plan) : Bool :=
  f.all fun r => !UniformAutarky.touches p.1 r || pays f p r

theorem check_iff (f : CNF Nat) (p : Plan) :
    check f p = true ↔ Autarky f p.1.toFinset (value f p) := by
  simp only [check, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, UniformAutarky.touches_iff, pays, List.any_eq_true,
    Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, List.mem_toFinset, Autarky]
  classical
  exact forall_congr' fun r => imp_congr_right fun _ => by rw [or_iff_not_imp_left, not_not]

def plans (f : CNF Nat) : List Plan := (proposedPlans f).filter (check f)

def chosen (f : CNF Nat) : List Nat := (plans f).flatMap Prod.fst

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (chosen f) f

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := UniformAutarky.erase_sublist _ _

private theorem plans_sat (f g : CNF Nat) (sub : g ⊆ f) (ps : List Plan)
    (safe : ∀ p ∈ ps, Autarky f p.1.toFinset (value f p)) :
    (UniformAutarky.erase (ps.flatMap Prod.fst) g).Satisfiable ↔ g.Satisfiable := by
  induction ps generalizing g with
  | nil =>
    have unchanged : UniformAutarky.erase [] g = g := by
      apply List.filter_eq_self.mpr
      intro r _
      simp [UniformAutarky.touches]
    exact iff_of_eq (congrArg CNF.Satisfiable unchanged)
  | cons p rest ih =>
    rw [List.flatMap_cons, AutarkyProfile.erase_append]
    have tail := ih (UniformAutarky.erase p.1 g)
      (fun _ hr => sub (UniformAutarky.mem_erase.mp hr).1)
      (fun q hq => safe q (List.mem_cons_of_mem _ hq))
    exact tail.trans (UniformAutarky.erase_prescribed_sat
      (fun r hr => safe p List.mem_cons_self r (sub hr)))

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  plans_sat f f (fun _ h => h) (plans f) (fun p hp => (check_iff f p).mp (List.mem_filter.mp hp).2)

theorem erase_chosen_sat {f g : CNF Nat} (sub : g ⊆ f) :
    (UniformAutarky.erase (chosen f) g).Satisfiable ↔ g.Satisfiable :=
  plans_sat f g sub (plans f) (fun p hp => (check_iff f p).mp (List.mem_filter.mp hp).2)

theorem candidate_chosen {f : CNF Nat} {h : Nat} {b : Bool} (live : h ∈ f.vars)
    (passed : Autarky f (candidate f h).toFinset (value f (candidate f h,h,b))) :
    candidate f h ⊆ chosen f := by
  intro v hv
  apply List.mem_flatMap.mpr
  refine ⟨(candidate f h,h,b),List.mem_filter.mpr ⟨?_,(check_iff ..).mpr passed⟩,hv⟩
  apply List.mem_flatMap.mpr
  refine ⟨h,CNF.mem_distinctVars.mpr live,?_⟩
  cases b <;> simp [proposed]

end CanonicalResidual.FenceLinks

#print axioms CanonicalResidual.FenceLinks.step_sat
