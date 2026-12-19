import ResidualBorrowedBoundedEliminationSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def mentionsEither (x y : Nat) (r : Clause') : Bool := mentions x r || mentions y r

def sharedRows (f : Rows) (x y : Nat) : Rows := f.filter fun r => !mentionsEither x y r

def localRows (f : Rows) (x y : Nat) : Rows := f.filter (mentionsEither x y)

def cofactor (body : Rows) (x y : Nat) (a b : Bool) : Rows :=
  tidy ((body.restrict x a).restrict y b)

def merge (base p q : Rows) : Rows := tidy (join base p q)

def pairHalf (base body : Rows) (x y : Nat) (bit : Bool) : Rows :=
  merge base (cofactor body x y bit false) (cofactor body x y bit true)

/-- Keep the common context outside all four cofactor computations. -/
def pairCandidate (f : Rows) (x y : Nat) : Rows :=
  let base := tidy (sharedRows f x y)
  let body := localRows f x y
  base ++ merge base (pairHalf base body x y false) (pairHalf base body x y true)

def eligiblePair (f : Rows) (x y : Nat) : Bool :=
  narrow f && (x != y) && f.vars.contains x && f.vars.contains y

def attemptPair (f : Rows) (x y : Nat) : Option Rows :=
  if eligiblePair f x y then
    let g := pairCandidate f x y
    if narrow g && decide (g.length ≤ f.length) then some g else none
  else none

private theorem merge_eval {base p q : Rows} {a : Nat → Bool} (common : base.eval a = true) :
    (merge base p q).eval a = true ↔ p.eval a = true ∨ q.eval a = true := by
  rw [merge,tidy_eval,join_eval_exact common]

theorem partition_eval (f : Rows) (x y : Nat) (a : Nat → Bool) :
    f.eval a = true ↔ (sharedRows f x y).eval a = true ∧ (localRows f x y).eval a = true := by
  constructor
  · intro model
    have holds := (CNF.eval_eq_true_iff ..).mp model
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => holds r (List.mem_filter.mp hr).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => holds r (List.mem_filter.mp hr).1)⟩
  · rintro ⟨same,new⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    cases h : mentionsEither x y r
    · exact (CNF.eval_eq_true_iff ..).mp same _ (List.mem_filter.mpr ⟨used,by simp [h]⟩)
    · exact (CNF.eval_eq_true_iff ..).mp new _ (List.mem_filter.mpr ⟨used,h⟩)

private theorem shared_excludes {f : Rows} {x y : Nat} {r : Clause'} {l : Literal Nat}
    (used : r ∈ sharedRows f x y) (seen : l ∈ r) : l.1 ≠ x ∧ l.1 ≠ y := by
  have no := (List.mem_filter.mp used).2
  change (!mentionsEither x y r) = true at no
  have miss : mentionsEither x y r ≠ true := by
    intro h
    rw [h] at no
    contradiction
  have use (v : Nat) (eq : l.1 = v) : mentions v r = true :=
    List.any_eq_true.mpr ⟨l,seen,beq_iff_eq.mpr eq⟩
  exact ⟨fun h => miss (Bool.or_eq_true_iff.mpr (Or.inl (use x h))),
    fun h => miss (Bool.or_eq_true_iff.mpr (Or.inr (use y h)))⟩

theorem shared_update (f : Rows) (x y : Nat) (a : Nat → Bool) (p q : Bool) :
    (sharedRows f x y).eval (Function.update (Function.update a y q) x p) =
      (sharedRows f x y).eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  have row (r : Clause') (hr : r ∈ sharedRows f x y) :
      r.eval (Function.update (Function.update a y q) x p) = true ↔ r.eval a = true := by
    simp only [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,hl,ev⟩
      obtain ⟨hx,hy⟩ := shared_excludes hr hl
      rw [Function.update_of_ne hx,Function.update_of_ne hy] at ev
      exact ⟨l,hl,ev⟩
    · rintro ⟨l,hl,ev⟩
      obtain ⟨hx,hy⟩ := shared_excludes hr hl
      exact ⟨l,hl,by rwa [Function.update_of_ne hx,Function.update_of_ne hy]⟩
  exact ⟨fun a r hr => (row r hr).mp (a r hr),fun a r hr => (row r hr).mpr (a r hr)⟩

private theorem eliminate_four {base body : Rows} {a : Nat → Bool} (common : base.eval a = true)
    (x y : Nat) :
    (merge base (pairHalf base body x y false) (pairHalf base body x y true)).eval a = true ↔
      ∃ p q : Bool, body.eval (Function.update (Function.update a y q) x p) = true := by
  rw [merge_eval common]
  unfold pairHalf
  rw [merge_eval common,merge_eval common]
  simp only [cofactor,tidy_eval,CNF.eval_restrict]
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨false,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨true,true,h⟩
  · rintro ⟨p,q,h⟩
    cases p <;> cases q
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem pairCandidate_exact (f : Rows) (x y : Nat) (a : Nat → Bool) :
    (pairCandidate f x y).eval a = true ↔
      ∃ p q : Bool, f.eval (Function.update (Function.update a y q) x p) = true := by
  unfold pairCandidate
  rw [CNF.eval_append,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨base,body⟩
    obtain ⟨p,q,yes⟩ := (eliminate_four base x y).mp body
    have staticTrue : (sharedRows f x y).eval a = true := by simpa only [tidy_eval] using base
    exact ⟨p,q,(partition_eval f x y _).mpr ⟨(shared_update f x y a p q).trans staticTrue,yes⟩⟩
  · rintro ⟨p,q,full⟩
    obtain ⟨staticTrue,body⟩ := (partition_eval f x y _).mp full
    have base : (tidy (sharedRows f x y)).eval a = true := by
      rw [tidy_eval,← shared_update f x y a p q]
      exact staticTrue
    exact ⟨base,(eliminate_four base x y).mpr ⟨p,q,body⟩⟩

private theorem merge_origin {base p q : Rows} {r : Clause'} {l : Literal Nat}
    (used : r ∈ merge base p q) (seen : l ∈ r) :
    (∃ s ∈ p,l ∈ s) ∨ (∃ s ∈ q,l ∈ s) := by
  obtain ⟨u,hu,hl⟩ := tidy_literal used seen
  obtain ⟨s,hs,t,ht,_,rfl⟩ := joined_mem.mp hu
  exact (List.mem_append.mp hl).imp (fun atS => ⟨s,hs,atS⟩) (fun atT => ⟨t,ht,atT⟩)

private theorem cofactor_origin {f : Rows} {x y : Nat} {p q : Bool} {r : Clause'} {l : Literal Nat}
    (used : r ∈ cofactor (localRows f x y) x y p q) (seen : l ∈ r) :
    l.1 ≠ x ∧ l.1 ≠ y ∧ ∃ s ∈ f,l ∈ s := by
  obtain ⟨u,hu,hl⟩ := tidy_literal used seen
  have missY := CNF.fst_ne_of_mem_restrict hu hl
  obtain ⟨t,ht,_,rfl⟩ := CNF.mem_restrict.mp hu
  have mid := (List.mem_filter.mp hl).1
  have missX := CNF.fst_ne_of_mem_restrict ht mid
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp ht
  exact ⟨missX,missY,s,(List.mem_filter.mp hs).1,(List.mem_filter.mp mid).1⟩

private theorem partial_origin {base f : Rows} {x y : Nat} {p : Bool} {r : Clause'} {l : Literal Nat}
    (used : r ∈ pairHalf base (localRows f x y) x y p) (seen : l ∈ r) :
    l.1 ≠ x ∧ l.1 ≠ y ∧ ∃ s ∈ f,l ∈ s := by
  rcases merge_origin used seen with ⟨s,hs,hl⟩ | ⟨s,hs,hl⟩
  · exact cofactor_origin hs hl
  · exact cofactor_origin hs hl

private theorem pair_literal_origin {f : Rows} {x y : Nat} {r : Clause'} {l : Literal Nat}
    (used : r ∈ pairCandidate f x y) (seen : l ∈ r) :
    l.1 ≠ x ∧ l.1 ≠ y ∧ ∃ s ∈ f,l ∈ s := by
  rcases List.mem_append.mp used with base | region
  · obtain ⟨s,hs,hl⟩ := tidy_literal base seen
    obtain ⟨missX,missY⟩ := shared_excludes hs hl
    exact ⟨missX,missY,s,(List.mem_filter.mp hs).1,hl⟩
  · rcases merge_origin region seen with ⟨s,hs,hl⟩ | ⟨s,hs,hl⟩
    · exact partial_origin hs hl
    · exact partial_origin hs hl

theorem pair_candidate_support (f : Rows) (x y : Nat) :
    (pairCandidate f x y).vars ⊆ f.vars ∧ x ∉ (pairCandidate f x y).vars ∧ y ∉ (pairCandidate f x y).vars := by
  refine ⟨?_,?_,?_⟩
  · intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
    obtain ⟨_,_,s,hs,hit⟩ := pair_literal_origin hr hl
    exact CNF.mem_vars.mpr ⟨s,hs,b,hit⟩
  · rintro h
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
    exact (pair_literal_origin hr hl).1 rfl
  · rintro h
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
    exact (pair_literal_origin hr hl).2.1 rfl

theorem attempt_pair_details {f g : Rows} {x y : Nat} (hit : attemptPair f x y = some g) :
    narrow f = true ∧ x ≠ y ∧ x ∈ f.vars ∧ y ∈ f.vars ∧
      narrow g = true ∧ g.length ≤ f.length ∧ g = pairCandidate f x y := by
  unfold attemptPair at hit
  split at hit
  next early =>
    dsimp only at hit
    split at hit
    next finished =>
      have shape := (Option.some.inj hit).symm
      subst g
      simp only [eligiblePair,Bool.and_eq_true_iff,bne_iff_ne,List.contains_iff_mem] at early
      obtain ⟨⟨⟨thin,ne⟩,hx⟩,hy⟩ := early
      exact ⟨thin,ne,hx,hy,(Bool.and_eq_true_iff.mp finished).1,of_decide_eq_true
        (Bool.and_eq_true_iff.mp finished).2,rfl⟩
    next => contradiction
  next => contradiction

theorem attempt_pair_ThreeSAT {f g : Rows} {x y : Nat} (hit : attemptPair f x y = some g) :
    g ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  obtain ⟨before,_,_,_,after,_,rfl⟩ := attempt_pair_details hit
  change (∀ r ∈ pairCandidate f x y,r.length ≤ 3) ∧ (pairCandidate f x y).Satisfiable ↔
      (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  rw [and_iff_right ((narrow_exact _).mp after),and_iff_right ((narrow_exact _).mp before)]
  constructor
  · rintro ⟨a,sat⟩
    obtain ⟨p,q,found⟩ := (pairCandidate_exact f x y a).mp sat
    exact ⟨_,found⟩
  · rintro ⟨a,sat⟩
    refine ⟨a,(pairCandidate_exact f x y a).mpr ⟨a x,a y,?_⟩⟩
    rwa [Function.update_eq_self_iff.mpr rfl,Function.update_eq_self_iff.mpr rfl]

#print axioms pairCandidate_exact
#print axioms pair_candidate_support
#print axioms attempt_pair_details
#print axioms attempt_pair_ThreeSAT

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs
