import ResidualBorrowedPairEliminationSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

/-- The pivot neighborhoods can share retained variables but never a row. -/
def separated (f : Rows) (x y : Nat) : Bool := !(affected f x).any (mentions y)

def splitCandidate (f : Rows) (x y : Nat) : Rows :=
  tidy (sharedRows f x y ++ candidate (affected f x) x ++ candidate (affected f y) y)

def attemptSplit (f : Rows) (x y : Nat) : Option Rows :=
  if eligiblePair f x y && separated f x y then
    let g := splitCandidate f x y
    if narrow g && decide (g.length ≤ f.length) then some g else none
  else none

private theorem separated_exact {f : Rows} {x y : Nat} (apart : separated f x y = true) :
    ∀ r ∈ f, mentions x r = true → mentions y r ≠ true := by
  intro r hr hx hy
  simp only [separated,Bool.not_eq_true',List.any_eq_false] at apart
  exact apart r (List.mem_filter.mpr ⟨hr,hx⟩) hy

private theorem x_avoids_y {f : Rows} {x y : Nat} (apart : separated f x y = true) :
    y ∉ (affected f x).vars := by
  intro h
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp h
  obtain ⟨inRoot,hx⟩ := List.mem_filter.mp hr
  exact separated_exact apart r inRoot hx ((mentions_exact ..).mpr ⟨b,seen⟩)

private theorem y_avoids_x {f : Rows} {x y : Nat} (apart : separated f x y = true) :
    x ∉ (affected f y).vars := by
  intro h
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp h
  obtain ⟨inRoot,hy⟩ := List.mem_filter.mp hr
  exact separated_exact apart r inRoot ((mentions_exact ..).mpr ⟨b,seen⟩) hy

private theorem common_avoids {f : Rows} {x y : Nat} :
    x ∉ (sharedRows f x y).vars ∧ y ∉ (sharedRows f x y).vars := by
  have absent {v : Nat} (pivot : v = x ∨ v = y) : v ∉ (sharedRows f x y).vars := by
    intro h
    obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp h
    have hit := (mentions_exact ..).mpr ⟨b,seen⟩
    have no := (List.mem_filter.mp hr).2
    change (!mentionsEither x y r) = true at no
    rcases pivot with rfl | rfl <;> simp [mentionsEither,hit] at no
  exact ⟨absent (Or.inl rfl),absent (Or.inr rfl)⟩

private theorem partition (f : Rows) (x y : Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ((sharedRows f x y).eval a = true ∧ (affected f x).eval a = true) ∧
      (affected f y).eval a = true := by
  constructor
  · intro model
    have holds := (CNF.eval_eq_true_iff ..).mp model
    exact ⟨⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => holds r (List.mem_filter.mp hr).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => holds r (List.mem_filter.mp hr).1)⟩,
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => holds r (List.mem_filter.mp hr).1)⟩
  · rintro ⟨⟨same,left⟩,right⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases hx : mentions x r
    · cases hy : mentions y r
      · exact (CNF.eval_eq_true_iff ..).mp same _ (List.mem_filter.mpr ⟨hr,by simp [mentionsEither,hx,hy]⟩)
      · exact (CNF.eval_eq_true_iff ..).mp right _ (List.mem_filter.mpr ⟨hr,hy⟩)
    · exact (CNF.eval_eq_true_iff ..).mp left _ (List.mem_filter.mpr ⟨hr,hx⟩)

theorem split_candidate_exact {f : Rows} {x y : Nat} (apart : separated f x y = true)
    (a : Nat → Bool) :
    (splitCandidate f x y).eval a = true ↔
      ∃ p q : Bool, f.eval (Function.update (Function.update a y q) x p) = true := by
  have independent (p q : Bool) :
      f.eval (Function.update (Function.update a y q) x p) = true ↔
      ((sharedRows f x y).eval a = true ∧ (affected f x).eval (Function.update a x p) = true) ∧
        (affected f y).eval (Function.update a y q) = true := by
    rw [partition f x y]
    have common : (sharedRows f x y).eval (Function.update (Function.update a y q) x p) =
        (sharedRows f x y).eval a := by
      apply CNF.eval_congr
      intro v hv
      rw [Function.update_of_ne (fun eq => common_avoids.1 (eq ▸ hv)),
        Function.update_of_ne (fun eq => common_avoids.2 (eq ▸ hv))]
    have left : (affected f x).eval (Function.update (Function.update a y q) x p) =
        (affected f x).eval (Function.update a x p) := by
      apply CNF.eval_congr
      intro v hv
      by_cases k : v = x
      · simp [k]
      · have ny : v ≠ y := by rintro rfl; exact x_avoids_y apart hv
        rw [Function.update_of_ne k,Function.update_of_ne k,Function.update_of_ne ny]
    have right : (affected f y).eval (Function.update (Function.update a y q) x p) =
        (affected f y).eval (Function.update a y q) := by
      apply CNF.eval_congr
      intro v hv
      have nx : v ≠ x := by rintro rfl; exact y_avoids_x apart hv
      exact Function.update_of_ne nx ..
    rw [common,left,right]
  simp only [splitCandidate,tidy_eval,CNF.eval_append,Bool.and_eq_true_iff,candidate_exact]
  constructor
  · rintro ⟨⟨same,p,lp⟩,q,rq⟩
    exact ⟨p,q,(independent p q).mpr ⟨⟨same,lp⟩,rq⟩⟩
  · rintro ⟨p,q,sat⟩
    obtain ⟨⟨same,lp⟩,rq⟩ := (independent p q).mp sat
    exact ⟨⟨same,p,lp⟩,q,rq⟩

theorem from_filtered {f : Rows} {keep : Clause' → Bool} :
    CNF.vars (f.filter keep) ⊆ f.vars := by
  intro v seen
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp seen
  exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,used⟩

theorem split_candidate_support {f : Rows} {x y : Nat} (apart : separated f x y = true) :
    (splitCandidate f x y).vars ⊆ f.vars ∧
      x ∉ (splitCandidate f x y).vars ∧ y ∉ (splitCandidate f x y).vars := by
  have sources {v : Nat} (used : v ∈ (splitCandidate f x y).vars) :
      v ∈ (sharedRows f x y).vars ∨ v ∈ (candidate (affected f x) x).vars ∨
        v ∈ (candidate (affected f y) y).vars := by
    obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp used
    obtain ⟨s,hs,h⟩ := tidy_literal hr seen
    rcases List.mem_append.mp hs with left | right
    · rcases List.mem_append.mp left with common | inX
      · exact Or.inl (CNF.mem_vars.mpr ⟨s,common,b,h⟩)
      · exact Or.inr (Or.inl (CNF.mem_vars.mpr ⟨s,inX,b,h⟩))
    · exact Or.inr (Or.inr (CNF.mem_vars.mpr ⟨s,right,b,h⟩))
  obtain ⟨subX,noX⟩ := candidate_support (affected f x) x
  obtain ⟨subY,noY⟩ := candidate_support (affected f y) y
  refine ⟨?_,?_,?_⟩
  · intro v h
    rcases sources h with h | h | h
    · exact from_filtered h
    · exact from_filtered (subX h)
    · exact from_filtered (subY h)
  · intro h
    rcases sources h with h | h | h
    · exact common_avoids.1 h
    · exact noX h
    · exact y_avoids_x apart (subY h)
  · intro h
    rcases sources h with h | h | h
    · exact common_avoids.2 h
    · exact x_avoids_y apart (subX h)
    · exact noY h

theorem tidy_length_le (f : Rows) : (tidy f).length ≤ f.length := by
  unfold tidy CNF.Sparsification.normalize
  refine (CNF.Sparsification.reduce_sublist _).length_le.trans
    ((CNF.Sparsification.dedupClauses_sublist _).length_le.trans ?_)
  simpa only [List.length_map] using (List.length_filter_le (fun r : Clause' => !SignedPropagationSubstitution.tautology r) f)

private theorem join_length_le (base p q : Rows) : (join base p q).length ≤ p.length * q.length := by
  induction p with
  | nil => simp [join]
  | cons r p ih =>
    simp only [join,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,
      Nat.one_mul] at ih ⊢
    simpa [Nat.add_comm] using Nat.add_le_add ih (List.length_filter_le (fun s => !covered base r s) q)

theorem local_projection_size (f : Rows) (v : Nat) :
    (candidate (affected f v) v).length ≤ (affected f v).length * (affected f v).length := by
  have none : static (affected f v) v = [] := by
    unfold affected static
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro r _
    cases mentions v r <;> simp
  unfold candidate
  rw [none]
  change (tidy (join [] (tidy ((affected (affected f v) v).restrict v false))
    (tidy ((affected (affected f v) v).restrict v true)))).length ≤ _
  apply (tidy_length_le _).trans ((join_length_le ..).trans ?_)
  apply Nat.mul_le_mul
  all_goals exact (tidy_length_le _).trans ((CNF.length_restrict_le ..).trans (List.length_filter_le ..))

/-- Bound on the number of rows passed to the final normalization. -/
theorem split_join_budget (f : Rows) (x y : Nat) :
    (sharedRows f x y ++ candidate (affected f x) x ++ candidate (affected f y) y).length ≤
      (sharedRows f x y).length + (affected f x).length * (affected f x).length +
        (affected f y).length * (affected f y).length := by
  simpa only [List.length_append] using
    Nat.add_le_add (Nat.add_le_add_left (local_projection_size f x) (sharedRows f x y).length)
      (local_projection_size f y)

theorem attempt_split_details {f g : Rows} {x y : Nat} (hit : attemptSplit f x y = some g) :
    narrow f = true ∧ x ≠ y ∧ x ∈ f.vars ∧ y ∈ f.vars ∧ separated f x y = true ∧
      narrow g = true ∧ g.length ≤ f.length ∧ g = splitCandidate f x y := by
  unfold attemptSplit at hit
  split at hit
  next early =>
    dsimp only at hit
    split at hit
    next finished =>
      have shape := (Option.some.inj hit).symm
      subst g
      simp only [eligiblePair,Bool.and_eq_true_iff,bne_iff_ne,List.contains_iff_mem] at early
      obtain ⟨⟨⟨⟨thin,ne⟩,hx⟩,hy⟩,apart⟩ := early
      exact ⟨thin,ne,hx,hy,apart,(Bool.and_eq_true_iff.mp finished).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp finished).2,rfl⟩
    next => contradiction
  next => contradiction

theorem attempt_split_ThreeSAT {f g : Rows} {x y : Nat} (hit : attemptSplit f x y = some g) :
    g ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  obtain ⟨before,_,_,_,apart,after,_,rfl⟩ := attempt_split_details hit
  change (∀ r ∈ splitCandidate f x y,r.length ≤ 3) ∧ (splitCandidate f x y).Satisfiable ↔
      (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  rw [and_iff_right ((narrow_exact _).mp after),and_iff_right ((narrow_exact _).mp before)]
  constructor
  · rintro ⟨a,sat⟩
    obtain ⟨p,q,found⟩ := (split_candidate_exact apart a).mp sat
    exact ⟨_,found⟩
  · rintro ⟨a,sat⟩
    refine ⟨a,(split_candidate_exact apart a).mpr ⟨a x,a y,?_⟩⟩
    rwa [Function.update_eq_self_iff.mpr rfl,Function.update_eq_self_iff.mpr rfl]

def crossWide : Rows :=
  [[(11,true),(1,true),(2,true)],[(11,true),(5,true)],[(11,false),(3,true),(4,true)],
    [(12,true),(5,true),(6,true)],[(12,true),(1,true)],[(12,false),(3,true),(4,true)]]

theorem cross_width_control :
    separated crossWide 11 12 = true ∧ narrow (candidate crossWide 11) = false ∧
      narrow (candidate crossWide 12) = false ∧
      attemptSplit crossWide 11 12 = some [[(5,true),(3,true),(4,true)],[(1,true),(3,true),(4,true)]] :=
  by decide +kernel

def fan (h start : Nat) : Rows :=
  ([start,start+1,start+2].map fun l => [(l,false),(h,true)]) ++
    ([start+3,start+4,start+5].map fun r => [(h,false),(r,false)])

def budgetControl : Rows :=
  fan 20 1 ++ fan 21 11 ++ ([1,2,3].flatMap fun l =>
    [[(l,false),(4,false),(22,true)],[(l+10,false),(14,false),(22,true)]])

theorem prior_pair_budget_control :
    budgetControl.length = 18 ∧ attempt budgetControl 20 = none ∧ attempt budgetControl 21 = none ∧
      narrow (pairCandidate budgetControl 20 21) = true ∧ (pairCandidate budgetControl 20 21).length = 24 ∧
      attemptPair budgetControl 20 21 = none ∧
      (attemptSplit budgetControl 20 21).map List.length = some 18 ∧
      binaryReady (splitCandidate budgetControl 20 21) = true := by decide +kernel

#print axioms split_candidate_exact
#print axioms split_candidate_support
#print axioms split_join_budget
#print axioms attempt_split_details
#print axioms attempt_split_ThreeSAT
#print axioms cross_width_control
#print axioms prior_pair_budget_control

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated
