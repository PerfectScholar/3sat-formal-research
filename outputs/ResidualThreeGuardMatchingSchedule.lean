import ResidualThreeGuardMatchingAutomatic

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic

open Cslib.Logic.PL
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

set_option maxHeartbeats 680000

def above (ns : List Nat) (n : Nat) : List Nat := ns.filter (fun k => decide (n < k))

def choices : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, ns => ns.flatMap (fun n => (choices k (above ns n)).map (n :: ·))

theorem choices_exact (k : Nat) (ns cut : List Nat) :
    cut ∈ choices k ns ↔ cut.length = k ∧ cut.Pairwise (· < ·) ∧ cut ⊆ ns := by
  induction k generalizing ns cut with
  | zero => cases cut <;> simp [choices]
  | succ k ih =>
    cases cut with
    | nil => simp [choices]
    | cons n rest =>
      constructor
      · intro used
        obtain ⟨first,inNames,found⟩ := List.mem_flatMap.mp used
        obtain ⟨tail,inChoices,same⟩ := List.mem_map.mp found
        obtain ⟨eqHead,eqRest⟩ := List.cons.inj same
        subst first
        subst tail
        obtain ⟨size,order,sub⟩ := (ih (above ns n) rest).mp inChoices
        have members (v : Nat) (h : v ∈ rest) : v ∈ ns ∧ n < v := by
          simpa [above,List.mem_filter] using sub h
        exact ⟨by simp [size],List.pairwise_cons.mpr ⟨fun v h => (members v h).2,order⟩,
          fun v used => (List.mem_cons.mp used).elim (fun eq => eq ▸ inNames) (fun h => (members v h).1)⟩
      · rintro ⟨size,order,sub⟩
        obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
        have kept : rest ⊆ above ns n := fun v h =>
          List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ h),decide_eq_true (head v h)⟩
        exact List.mem_flatMap.mpr ⟨n,sub List.mem_cons_self,List.mem_map.mpr
          ⟨rest,(ih (above ns n) rest).mpr ⟨by simpa using size,tail,kept⟩,rfl⟩⟩

def candidates (f : CNF Nat) : List (List Nat) :=
  let names := f.distinctVars
  choices 0 names ++ choices 1 names ++ choices 2 names ++ choices 3 names

theorem candidates_exact (f : CNF Nat) (cut : List Nat) :
    cut ∈ candidates f ↔ cut.length ≤ 3 ∧ cut.Pairwise (· < ·) ∧ cut ⊆ f.distinctVars := by
  simp only [candidates,List.mem_append,choices_exact]
  constructor
  · rintro (((⟨len,order,sub⟩ | ⟨len,order,sub⟩) | ⟨len,order,sub⟩) | ⟨len,order,sub⟩) <;>
      exact ⟨by omega,order,sub⟩
  · rintro ⟨cap,order,sub⟩
    have cases : cut.length = 0 ∨ cut.length = 1 ∨ cut.length = 2 ∨ cut.length = 3 := by omega
    rcases cases with c | c | c | c
    · exact Or.inl (Or.inl (Or.inl ⟨c,order,sub⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨c,order,sub⟩))
    · exact Or.inl (Or.inr ⟨c,order,sub⟩)
    · exact Or.inr ⟨c,order,sub⟩

def trial (q : Query) : Option (CNF Nat) :=
  let proposed := sweep q
  if proposed.length < q.1.length then some proposed else none

def find (f : CNF Nat) : Option (CNF Nat) := (candidates f).findSome? (fun cut => trial (f,cut))
def step (f : CNF Nat) : CNF Nat := (find f).getD f
def rounds (f : CNF Nat) (k : Nat) : CNF Nat := (step^[k]) f
def closure (f : CNF Nat) : CNF Nat := rounds f f.length
def solve (f : CNF Nat) : Option Bool := Star.solve (closure f)

theorem find_spec {f g : CNF Nat} (hit : find f = some g) :
    ∃ cut ∈ candidates f, g = sweep (f,cut) ∧ g.length < f.length := by
  obtain ⟨cut,listed,result⟩ := List.exists_of_findSome?_eq_some hit
  change (if (sweep (f,cut)).length < f.length then some (sweep (f,cut)) else none) = some g at result
  split at result
  · rename_i smaller
    obtain rfl := Option.some.inj result
    exact ⟨cut,listed,rfl,smaller⟩
  · cases result

theorem find_none_iff (f : CNF Nat) : find f = none ↔
    ∀ cut, cut.length ≤ 3 → cut.Pairwise (· < ·) → cut ⊆ f.distinctVars → (sweep (f,cut)).length = f.length := by
  unfold find
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro idle cut cap sort sub
    have h := idle cut ((candidates_exact f cut).mpr ⟨cap,sort,sub⟩)
    have le : (sweep (f,cut)).length ≤ f.length := sweep_le (f,cut)
    change (if (sweep (f,cut)).length < f.length then some (sweep (f,cut)) else none) = none at h
    split at h
    · cases h
    · omega
  · intro stable cut used
    obtain ⟨cap,order,sub⟩ := (candidates_exact f cut).mp used
    have h := stable cut cap order sub
    simp [trial,h]

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  unfold step
  cases h : find f with
  | none => rfl
  | some g =>
    obtain ⟨cut,_,rfl,_⟩ := find_spec h
    exact sweep_sat (f,cut)

theorem step_size (f : CNF Nat) : (step f).length ≤ f.length := by
  unfold step
  cases h : find f with
  | none => exact Nat.le_refl _
  | some g => exact (find_spec h).choose_spec.2.2.le

theorem step_shape (f : CNF Nat) :
    (∀ r ∈ step f,r ∈ f ∨ r.length ≤ 3) ∧ (step f).flatten ⊆ f.flatten := by
  unfold step
  cases h : find f with
  | none => exact ⟨fun _ used => .inl used,List.Subset.refl _⟩
  | some g =>
    obtain ⟨cut,_,rfl,_⟩ := find_spec h
    exact sweep_shape (f,cut)

theorem rounds_sat (f : CNF Nat) (n : Nat) : (rounds f n).Satisfiable ↔ f.Satisfiable := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [rounds,Function.iterate_succ_apply'] using (step_sat (rounds f n)).trans ih

theorem rounds_bounds (f : CNF Nat) (n : Nat) :
    (rounds f n).length ≤ f.length ∧
    (∀ r ∈ rounds f n,r ∈ f ∨ r.length ≤ 3) ∧ (rounds f n).flatten ⊆ f.flatten := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _ used => .inl used,List.Subset.refl _⟩
  | succ n ih =>
    have same : rounds f (n+1) = step (rounds f n) := Function.iterate_succ_apply' step n f
    rw [same]
    exact ⟨(step_size _).trans ih.1,fun r h => ((step_shape _).1 r h).elim (ih.2.1 r) Or.inr,
      fun _ h => ih.2.2 ((step_shape _).2 h)⟩

private theorem fixed_after (n : Nat) (f : CNF Nat) (budget : f.length ≤ n) : find (rounds f n) = none := by
  induction n generalizing f with
  | zero =>
    cases h : find f with
    | none => exact h
    | some g =>
      have shorter := (find_spec h).choose_spec.2.2
      omega
  | succ n ih =>
    cases h : find f with
    | none =>
      have idle : step f = f := by simp [step,h]
      rw [rounds,Function.iterate_fixed idle,h]
    | some g =>
      have smaller := (find_spec h).choose_spec.2.2
      have one : step f = g := by simp [step,h]
      rw [rounds,Function.iterate_succ_apply,one]
      exact ih g (by omega)

theorem closure_fixed (f : CNF Nat) : find (closure f) = none := fixed_after _ f (Nat.le_refl _)

theorem closure_sat (f : CNF Nat) : (closure f).Satisfiable ↔ f.Satisfiable := rounds_sat f _

theorem solve_exact {f : CNF Nat} {b : Bool} (yes : solve f = some b) : b = true ↔ f.Satisfiable :=
  (Star.solve_exact yes).trans (closure_sat f)

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic
