import PropagationRepair

/-! A simultaneous overwrite needs one common audit per possible changed literal. -/
namespace JointPropagationRepair

open Cslib.Logic.PL Finset ForwardKnowledge PropagationRepair

variable {V : Type} [DecidableEq V]

def write (a : V → Bool) : List (Literal V) → V → Bool
  | [] => a
  | l :: tail => LocalWitnessRepair.overwrite (write a tail) l.1 l.2

def restrictPlan (f : CNF V) : List (Literal V) → CNF V
  | [] => f
  | l :: tail => restrictPlan (LocalWitnessRepair.restrict f l.1 l.2) tail

def SafePlan (f : CNF V) (plan : List (Literal V)) : Prop :=
  ∀ a, f.eval a = true → f.eval (write a plan) = true

theorem restrictPlan_eval (f : CNF V) (plan : List (Literal V)) (a : V → Bool) :
    (restrictPlan f plan).eval a = f.eval (write a plan) := by
  induction plan generalizing f with
  | nil => rfl
  | cons l tail ih =>
    rw [restrictPlan, ih, LocalWitnessRepair.restrict_eval, write]

theorem restrictPlan_length (f : CNF V) (plan : List (Literal V)) :
    (restrictPlan f plan).length ≤ f.length := by
  induction plan generalizing f with
  | nil => exact le_rfl
  | cons l tail ih =>
    exact (ih _).trans (LocalWitnessRepair.restrict_length f l.1 l.2)

theorem write_unchanged (a : V → Bool) (plan : List (Literal V))
    (holds : ∀ l ∈ plan, a l.1 = l.2) : write a plan = a := by
  induction plan with
  | nil => rfl
  | cons l tail ih =>
    rw [write, ih (fun j hj => holds j (List.mem_cons_of_mem _ hj))]
    funext v
    by_cases same : v = l.1
    · subst v
      simp [LocalWitnessRepair.overwrite, holds l (by simp)]
    · simp [LocalWitnessRepair.overwrite, same]

theorem write_outside (a : V → Bool) (plan : List (Literal V)) (v : V)
    (outside : ∀ l ∈ plan, v ≠ l.1) : write a plan v = a v := by
  induction plan with
  | nil => rfl
  | cons l tail ih =>
    simp [write, LocalWitnessRepair.overwrite, outside l (by simp),
      ih (fun j hj => outside j (List.mem_cons_of_mem _ hj))]

def audit (f : CNF V) (plan : List (Literal V)) : Bool :=
  let program := compile f
  let target := restrictPlan f plan
  f.any List.isEmpty || plan.all fun l =>
    let base := close program {opposite l}
    target.all (query program base)

theorem audit_sound (f : CNF V) (plan : List (Literal V)) (passes : audit f plan = true) :
    SafePlan f plan := by
  intro a model
  classical
  by_cases unchanged : ∀ l ∈ plan, a l.1 = l.2
  · rw [write_unchanged a plan unchanged]
    exact model
  push Not at unchanged
  obtain ⟨l, present, diff⟩ := unchanged
  have parentTrue := (CNF.eval_eq_true_iff _ _).mp model
  have checked : (restrictPlan f plan).all (query (compile f) (close (compile f) {opposite l})) = true := by
    rcases Bool.or_eq_true_iff.mp passes with empty | certified
    · obtain ⟨c, member, hc⟩ := List.any_eq_true.mp empty
      obtain rfl := List.isEmpty_iff.mp hc
      simpa using parentTrue [] member
    · exact List.all_eq_true.mp certified l present
  have seed : All (fun t : Literal V => a t.1 = t.2) ({opposite l} : Finset (Literal V)) := by
    intro t ht
    obtain rfl := mem_singleton.mp ht
    cases h : a l.1 <;> cases s : l.2 <;> simp_all [opposite]
  rw [← restrictPlan_eval]
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c member
  exact query_entails f a _ c model
    (close_sound _ _ (compile_sound f a model) _ seed)
    (List.all_eq_true.mp checked c member)

theorem audit_sat (f : CNF V) (plan : List (Literal V)) (passes : audit f plan = true) :
    (restrictPlan f plan).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨write a plan, (restrictPlan_eval f plan a) ▸ h⟩
  · rintro ⟨a, h⟩
    exact ⟨a, (restrictPlan_eval f plan a).symm ▸ audit_sound f plan passes a h⟩

theorem query_count (f : CNF V) (plan : List (Literal V)) :
    (plan.flatMap (fun l => (restrictPlan f plan).map (fun c => (l, c)))).length ≤
      plan.length * f.length := by
  have lengthFor (ls : List (Literal V)) :
      (ls.flatMap (fun l => (restrictPlan f plan).map (fun c => (l, c)))).length =
        ls.length * (restrictPlan f plan).length := by
    induction ls with
    | nil => simp
    | cons l ls ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [lengthFor]
  exact Nat.mul_le_mul_left _ (restrictPlan_length f plan)

end JointPropagationRepair

/-! For consensus, a safe nonempty constant overwrite must cover every variable. -/
namespace ConsensusRepair

open Cslib.Logic.PL JointPropagationRepair Finset

abbrev Var (n : Nat) := Option (Fin n)

def formula (n : Nat) : CNF (Var n) :=
  (List.finRange n).flatMap fun i =>
    [[(none, false), (some i, true)], [(none, true), (some i, false)]]

theorem consensus (n : Nat) (a : Var n → Bool) :
    (formula n).eval a = true ↔ ∀ v, a v = a none := by
  have pairEval (i : Fin n) :
      (CNF.eval a ([[(none, false), (some i, true)], [(none, true), (some i, false)]] :
        CNF (Var n))) = true ↔ a (some i) = a none := by
    cases p : a none <;> cases q : a (some i) <;> simp [p, q]
  simp only [formula, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies, pairEval]
  exact ⟨fun h v => by cases v with | none => rfl | some i => exact h i, fun h i => h (some i)⟩

theorem no_proper_plan (n : Nat) (l : Literal (Var n)) (tail : List (Literal (Var n)))
    (v : Var n) (outside : ∀ h ∈ l :: tail, v ≠ h.1) :
    ¬ SafePlan (formula n) (l :: tail) := by
  intro safe
  let a : Var n → Bool := fun _ => !l.2
  have model : (formula n).eval a = true := (consensus _ _).mpr (fun _ => rfl)
  have after := (consensus _ _).mp (safe a model)
  have new : write a (l :: tail) l.1 = l.2 := by simp [write, LocalWitnessRepair.overwrite]
  have old : write a (l :: tail) v = !l.2 := write_outside a _ v outside
  have impossible : l.2 = !l.2 := new.symm.trans ((after l.1).trans ((after v).symm.trans old))
  cases s : l.2 <;> simp [s] at impossible

theorem required_size (n : Nat) (l : Literal (Var n)) (tail : List (Literal (Var n)))
    (safe : SafePlan (formula n) (l :: tail)) : n + 1 ≤ (l :: tail).length := by
  classical
  have all : ((l :: tail).map Prod.fst).toFinset = (univ : Finset (Var n)) := by
    apply eq_univ_iff_forall.mpr
    intro v
    by_contra absent
    refine no_proper_plan n l tail v (fun h member eq => absent ?_) safe
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, member, eq.symm⟩)
  have size := ((l :: tail).map Prod.fst).toFinset_card_le
  rw [all, card_univ] at size
  simpa [Nat.add_comm] using size

def fullPlan (n : Nat) : List (Literal (Var n)) :=
  (none, true) :: (List.finRange n).map fun i => (some i, true)

theorem full_plan_size (n : Nat) : (fullPlan n).length = n + 1 := by
  simp [fullPlan]

theorem full_plan_safe (n : Nat) : SafePlan (formula n) (fullPlan n) := by
  intro a _
  have writes (plan : List (Literal (Var n))) (bits : ∀ l ∈ plan, l.2 = true)
      (v : Var n) (present : (v, true) ∈ plan) : write a plan v = true := by
    induction plan with
    | nil => simp at present
    | cons l tail ih =>
      by_cases same : v = l.1
      · simp [write, LocalWitnessRepair.overwrite, same, bits l (by simp)]
      · have kept : (v, true) ∈ tail :=
          (List.mem_cons.mp present).resolve_left (fun eq => same (congrArg Prod.fst eq))
        simp [write, LocalWitnessRepair.overwrite, same,
          ih (fun h hh => bits h (List.mem_cons_of_mem _ hh)) kept]
  have allTrue : ∀ v, write a (fullPlan n) v = true := by
    intro v
    apply writes
    · intro l member
      rcases List.mem_cons.mp member with rfl | h
      · rfl
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        rfl
    · cases v with
      | none => simp [fullPlan]
      | some i =>
        unfold fullPlan
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  exact (consensus _ _).mpr (fun v => (allTrue v).trans (allTrue none).symm)

end ConsensusRepair

#print axioms JointPropagationRepair.audit_sound
#print axioms JointPropagationRepair.audit_sat
#print axioms JointPropagationRepair.query_count
#print axioms ConsensusRepair.no_proper_plan
#print axioms ConsensusRepair.required_size
#print axioms ConsensusRepair.full_plan_safe
