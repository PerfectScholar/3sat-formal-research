import ResidualCyclicWindowRelativeBinary

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred

open Cslib.Logic.PL Cslib.Complexity
open ScopeConsistency (Tables Models)
open ScopeAffineSamples (visible)
open PhaseJoin (AffineClauseVolume.Satisfiable)
open RelativeBinary (Plan check check_mono eraseName pick pick_sublist support support_spec emit prepare labels)

def sweep (plan : Plan) (keep order : List Nat) : List Nat := order.foldl (pick plan) keep

theorem sweep_sublist (plan : Plan) (keep order : List Nat) : (sweep plan keep order).Sublist keep := by
  induction order generalizing keep with
  | nil => exact List.Sublist.refl _
  | cons v tail ih => exact (ih (pick plan keep v)).trans (pick_sublist plan keep v)

theorem sweep_preserves {plan : Plan} {keep : List Nat} (starts : check plan keep = true) (order : List Nat) :
    check plan (sweep plan keep order) = true := by
  induction order generalizing keep with
  | nil => exact starts
  | cons v tail ih =>
    apply ih
    dsimp only [pick]
    split <;> assumption

def defer (plan : Plan) (initial : List Nat) (v : Nat) : List Nat :=
  pick plan (sweep plan initial (eraseName initial v)) v

theorem defer_preserves {plan : Plan} {initial : List Nat} (starts : check plan initial = true) (v : Nat) :
    check plan (defer plan initial v) = true := by
  exact sweep_preserves (sweep_preserves starts _) [v]

private theorem skip_retained {plan : Plan} {keep order : List Nat} {v : Nat}
    (retained : v ∈ sweep plan keep order) :
    sweep plan keep (eraseName order v) = sweep plan keep order := by
  induction order generalizing keep with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = v
    · subst x
      have stays := (sweep_sublist plan (pick plan keep v) xs).subset retained
      have untouched : pick plan keep v = keep := by
        cases h : check plan (eraseName keep v) with
        | false => simp [pick,h]
        | true =>
          have removed : pick plan keep v = eraseName keep v := by simp [pick,h]
          rw [removed] at stays
          simp [eraseName] at stays
      have rest : v ∈ sweep plan keep xs := by
        change v ∈ sweep plan (pick plan keep v) xs at retained
        rwa [untouched] at retained
      simpa [eraseName,sweep,untouched] using ih rest
    · have rest : v ∈ sweep plan (pick plan keep x) xs := retained
      have result := ih rest
      have first : (x != v) = true := by simp [eq]
      change sweep plan keep ((x :: xs).filter (· != v)) = _
      simp only [List.filter_cons,first,ite_true]
      exact result

theorem defer_retained {plan : Plan} {initial : List Nat} {v : Nat}
    (starts : check plan initial = true) (retained : v ∈ support plan initial) :
    defer plan initial v = support plan initial := by
  have unchanged := skip_retained (plan := plan) (order := initial) retained
  have refused := (support_spec starts).2.2 v retained
  simp only [defer,unchanged]
  change pick plan (support plan initial) v = support plan initial
  simp [pick,refused]

def dropped (initial base : List Nat) : List Nat := initial.filter fun v => !base.contains v

def answerAt (g : XORSAT.System) (plan : Plan) (keep : List Nat) : Option Bool :=
  AffineBinaryAbsorption.solveBinary (g,(emit plan keep).relabel visible)

theorem answerAt_exact {ts : Tables} {keep : List Nat} {b : Bool} (small : ProjectedAffine.Small ts)
    (accepted : check (prepare (ProjectedAffine.guide ts) ts) keep = true)
    (out : answerAt (ProjectedAffine.guide ts) (prepare (ProjectedAffine.guide ts) ts) keep = some b) :
    b = true ↔ ∃ a,Models ts a := by
  refine (AffineBinaryAbsorption.solveBinary_exact out).trans ⟨?_,?_⟩
  · rintro ⟨a,holds,sat⟩
    rw [CNF.eval_relabel] at sat
    exact ⟨a ∘ visible,(check_exact small accepted a holds).mp sat⟩
  · rintro ⟨a,sat⟩
    obtain ⟨w,holds,same⟩ := ProjectedAffine.guide_accepts sat
    have agrees : w ∘ visible = a := funext same
    refine ⟨w,holds,?_⟩
    rw [CNF.eval_relabel]
    exact (check_exact small accepted w holds).mpr (agrees.symm ▸ sat)

def scan (g : XORSAT.System) (plan : Plan) (initial base : List Nat) : Option Bool :=
  (dropped initial base).findSome? fun v => answerAt g plan (defer plan initial v)

def choose (g : XORSAT.System) (plan : Plan) (initial : List Nat) : Option Bool :=
  if check plan initial then
    let base := support plan initial
    (answerAt g plan base).orElse fun _ => scan g plan initial base
  else none

theorem choose_none_iff {g : XORSAT.System} {plan : Plan} {initial : List Nat}
    (starts : check plan initial = true) :
    choose g plan initial = none ↔
      answerAt g plan (support plan initial) = none ∧
      ∀ v ∈ initial, answerAt g plan (defer plan initial v) = none := by
  cases old : answerAt g plan (support plan initial) with
  | none =>
    simp only [choose,starts,ite_true,old,Option.orElse_none,scan,List.findSome?_eq_none_iff,
      true_and]
    constructor
    · intro none v used
      by_cases kept : v ∈ support plan initial
      · rw [defer_retained starts kept,old]
      · exact none v (List.mem_filter.mpr ⟨used,by simp [kept]⟩)
    · intro none v used
      exact none v (List.mem_filter.mp used).1
  | some b => simp [choose,starts,old]

def finish (ts : Tables) : Option Bool :=
  choose (ProjectedAffine.guide ts) (prepare (ProjectedAffine.guide ts) ts) (labels ts)

theorem finish_exact {ts : Tables} {b : Bool} (small : ProjectedAffine.Small ts)
    (got : finish ts = some b) : b = true ↔ ∃ a,Models ts a := by
  let g := ProjectedAffine.guide ts
  let p := prepare g ts
  let n := labels ts
  change choose g p n = some b at got
  dsimp only [choose] at got
  split at got
  · rename_i starts
    cases old : answerAt g p (support p n) with
    | some c =>
      have eq : c = b := by simpa [old] using got
      exact eq ▸ answerAt_exact small (support_spec starts).1 old
    | none =>
      have found : scan g p n (support p n) = some b := by simpa [old] using got
      obtain ⟨v,_,cert⟩ := List.exists_of_findSome?_eq_some found
      exact answerAt_exact small (defer_preserves starts v) cert
  · contradiction

def solveTables (ts : Tables) : Option Bool := finish (ProjectedAffine.close ts)

theorem solveTables_exact {ts : Tables} {b : Bool} (small : ProjectedAffine.Small ts)
    (got : solveTables ts = some b) : b = true ↔ ∃ a,Models ts a :=
  (finish_exact (ProjectedAffine.close_small small) got).trans (exists_congr (ProjectedAffine.close_exact ts))

theorem finish_retains {ts : Tables} {b : Bool} (old : RelativeBinary.finish ts = some b) :
    finish ts = some b := by
  dsimp only [RelativeBinary.finish] at old
  split at old
  · rename_i starts
    change answerAt (ProjectedAffine.guide ts) (prepare (ProjectedAffine.guide ts) ts)
      (support (prepare (ProjectedAffine.guide ts) ts) (labels ts)) = some b at old
    simp [finish,choose,starts,old]
  · contradiction

#print axioms sweep_preserves
#print axioms defer_retained
#print axioms choose_none_iff
#print axioms solveTables_exact
#print axioms finish_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred
