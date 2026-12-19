import SignedPropagationSubstitution

/-! Deterministic, cached pivot selection and bounded repetition. -/
namespace SignedSubstitutionIteration

open Cslib.Logic.PL Finset ForwardKnowledge PropagationRepair SignedPropagationSubstitution
open WitnessRepairIteration (active)

variable {V : Type} [DecidableEq V]

def labels (f : CNF V) : List V := (LocalWitnessRepair.scope f []).dedup

theorem variables_mem (f : CNF V) (v : V) : v ∈ labels f ↔ v ∈ active f := by
  simp [labels, active]

theorem variables_length (f : CNF V) : (labels f).length = (active f).card := by
  have eq : (labels f).toFinset = active f := by
    ext v
    exact List.mem_toFinset.trans (variables_mem f v)
  rw [← eq]
  have unique : (labels f).Nodup := List.nodup_dedup _
  exact (List.toFinset_card_of_nodup unique).symm

private def candidate (program : List (Rule (Literal V))) (vs : List V) (x : V) :
    Option (Probe V) :=
  let info := probe program x
  if vs.any (fun v => (offset info v).isSome) then some info else none

def pick (f : CNF V) : Option (Probe V) :=
  let program := compile f
  let vs := labels f
  vs.findSome? (candidate program vs)

theorem pick_some (f : CNF V) (p : Probe V) (selected : pick f = some p) :
    ∃ x ∈ active f, p = probe (compile f) x ∧ (removed f p).Nonempty := by
  change (labels f).findSome? (candidate (compile f) (labels f)) = some p at selected
  obtain ⟨x, considered, accepted⟩ := List.exists_of_findSome?_eq_some selected
  have inF := (variables_mem f x).mp considered
  unfold candidate at accepted
  dsimp only at accepted
  split at accepted
  · rename_i useful
    obtain rfl := Option.some.inj accepted
    obtain ⟨v, inF', recognized⟩ := List.any_eq_true.mp useful
    exact ⟨x, inF, rfl, v, mem_filter.mpr ⟨(variables_mem f v).mp inF', recognized⟩⟩
  · contradiction

theorem pick_none (f : CNF V) :
    pick f = none ↔ ∀ x ∈ active f, ∀ v ∈ active f, offset (probe (compile f) x) v = none := by
  rw [pick, List.findSome?_eq_none_iff]
  constructor
  · intro fails x hx v hv
    have missed := fails x ((variables_mem f x).mpr hx)
    cases found : offset (probe (compile f) x) v
    · rfl
    · have yes : (labels f).any (fun v => (offset (probe (compile f) x) v).isSome) = true :=
        List.any_eq_true.mpr ⟨v, (variables_mem f v).mpr hv, by simp [found]⟩
      simp [candidate, yes] at missed
  · intro fails x hx
    have no : (labels f).any (fun v => (offset (probe (compile f) x) v).isSome) = false := by
      apply List.any_eq_false.mpr
      intro v hv
      simp [fails x ((variables_mem f x).mp hx) v ((variables_mem f v).mp hv)]
    simp [candidate, no]

def iterate : Nat → CNF V → CNF V × List (Probe V)
  | 0, f => (f, [])
  | fuel + 1, f =>
      match pick f with
      | none => (f, [])
      | some p =>
        let next := iterate fuel (rewrite (mapping p) f)
        (next.1, p :: next.2)

def lift (a : V → Bool) : List (Probe V) → V → Bool
  | [] => a
  | p :: tail => restore (mapping p) (lift a tail)

theorem iterate_eval (fuel : Nat) (f : CNF V) (a : V → Bool) :
    (iterate fuel f).1.eval a = f.eval (lift a (iterate fuel f).2) := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    cases selected : pick f with
    | none => simp [iterate, selected, lift]
    | some p =>
      simp only [iterate, selected, lift]
      rw [ih, rewrite_eval]

theorem iterate_sat (fuel : Nat) (f : CNF V) :
    (iterate fuel f).1.Satisfiable ↔ f.Satisfiable := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    cases selected : pick f with
    | none => simp [iterate, selected]
    | some p =>
      obtain ⟨x, _, rfl, _⟩ := pick_some f p selected
      simp only [iterate, selected]
      exact (ih _).trans (rewrite_sat f x)

theorem iterate_closed (fuel : Nat) (f : CNF V) (enough : (active f).card ≤ fuel) :
    pick (iterate fuel f).1 = none := by
  induction fuel generalizing f with
  | zero =>
    change pick f = none
    apply (pick_none f).mpr
    have empty := card_eq_zero.mp (Nat.le_zero.mp enough)
    simp [empty]
  | succ fuel ih =>
    cases selected : pick f with
    | none => simp [iterate, selected]
    | some p =>
      obtain ⟨x, hx, eq, someRemoved⟩ := pick_some f p selected
      have pivotIn : p.pivot ∈ active f := by simpa [eq, probe] using hx
      have bound := contraction f p pivotIn
      have one := card_pos.mpr someRemoved
      simp only [iterate, selected]
      exact ih _ (by omega)

theorem iterate_budget (fuel : Nat) (f : CNF V) :
    (iterate fuel f).2.length + (active (iterate fuel f).1).card ≤ (active f).card := by
  induction fuel generalizing f with
  | zero => simp [iterate]
  | succ fuel ih =>
    cases selected : pick f with
    | none => simp [iterate, selected]
    | some p =>
      obtain ⟨x, hx, eq, someRemoved⟩ := pick_some f p selected
      have pivotIn : p.pivot ∈ active f := by simpa [eq, probe] using hx
      have bound := contraction f p pivotIn
      have one := card_pos.mpr someRemoved
      have previous := ih (rewrite (mapping p) f)
      simp only [iterate, selected, List.length_cons]
      omega

def probeSeeds (f : CNF V) : List (Literal V) :=
  (labels f).flatMap fun v => [(v, false), (v, true)]

theorem probe_count (f : CNF V) : (probeSeeds f).length = 2 * (active f).card := by
  have count (vs : List V) : (vs.flatMap (fun v => [(v, false), (v, true)])).length =
      2 * vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp [ih, Nat.mul_succ]
  rw [probeSeeds, count, variables_length]

def scanVisits (f : CNF V) : Nat :=
  let program := compile f
  ((probeSeeds f).map (fun l => sweeps program (heads program \ {l}).card {l} * program.length)).sum

theorem scan_bound (f : CNF V) : scanVisits f ≤ 2 * (active f).card * (compile f).length ^ 2 := by
  let program := compile f
  have sumBound (starts : List (Literal V)) :
      (starts.map (fun l => sweeps program (heads program \ {l}).card {l} * program.length)).sum ≤
        starts.length * program.length ^ 2 := by
    induction starts with
    | nil => simp
    | cons l tail ih =>
      have limit : sweeps program (heads program \ {l}).card {l} * program.length ≤ program.length ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (close_sweeps_le_rules program {l})
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  unfold scanVisits
  rw [← probe_count f]
  exact sumBound _

end SignedSubstitutionIteration

#print axioms SignedSubstitutionIteration.iterate_eval
#print axioms SignedSubstitutionIteration.iterate_sat
#print axioms SignedSubstitutionIteration.iterate_closed
#print axioms SignedSubstitutionIteration.iterate_budget
#print axioms SignedSubstitutionIteration.scan_bound
