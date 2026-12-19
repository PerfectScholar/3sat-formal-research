import ResidualAffineSignalExteriorSupportCliquePeel

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names)
open Triangle (Edges)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 7500
set_option maxHeartbeats 4750000

abbrev Scan := Names × Bool

def atPivot (q : Local) : Option (Nat × List Names) := (options q).map fun xs => (q.2,xs)

def pick (q : Edges × Names) : Option (Nat × List Names) := q.2.findSome? fun v => atPivot (q,v)

theorem pick_exact {es : Edges} {pool : Names} {v : Nat} {xs : List Names} (found : pick (es,pool) = some (v,xs)) :
    v ∈ pool ∧ options ((es,pool),v) = some xs := by
  obtain ⟨w,used,result⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨offers,got,same⟩ := Option.map_eq_some_iff.mp result
  cases same
  exact ⟨used,got⟩

theorem cover_step {g : Graph} {pool : Names} {v : Nat} {offers : List Names}
    (used : v ∈ pool) (found : options ((g.1,pool),v) = some offers) :
    CoverWithin g pool ↔
      (offers.any fun xs => hitsCheck (g.2,xs)) = true ∨ CoverWithin g (without (pool,v)) := by
  obtain ⟨sound,absorb⟩ := options_exact used found
  constructor
  · rintro ⟨xs,within,nonempty,clique,hit⟩
    by_cases yes : v ∈ xs
    · obtain ⟨ys,seen,sub⟩ := absorb xs within clique yes
      left
      apply List.any_eq_true.mpr
      refine ⟨ys,seen,(hitsCheck_exact _).mpr ?_⟩
      intro row hrow
      obtain ⟨x,inRow,inside⟩ := hit row hrow
      exact ⟨x,inRow,sub inside⟩
    · exact .inr ⟨xs,fun _ hx => mem_without.mpr ⟨within hx,fun eq => yes (eq ▸ hx)⟩,nonempty,clique,hit⟩
  · rintro (matched | ⟨xs,within,nonempty,clique,hit⟩)
    · obtain ⟨ys,seen,yes⟩ := List.any_eq_true.mp matched
      obtain ⟨within,nonempty,clique⟩ := sound ys seen
      exact ⟨ys,within,nonempty,clique,(hitsCheck_exact _).mp yes⟩
    · exact ⟨xs,fun _ hx => (mem_without.mp (within hx)).1,nonempty,clique,hit⟩

def update (g : Graph) (pool : Names) (choice : Nat × List Names) : Scan :=
  (without (pool,choice.1),choice.2.any fun xs => hitsCheck (g.2,xs))

def step (g : Graph) (s : Scan) : Scan :=
  if s.2 then s else (pick (g.1,s.1)).elim s (update g s.1)

theorem step_preserves (g : Graph) (s : Scan) :
    s.2 = true ∨ CoverWithin g s.1 ↔ (step g s).2 = true ∨ CoverWithin g (step g s).1 := by
  by_cases yes : s.2 = true
  · rw [step,ite_eq_left yes]
  · cases found : pick (g.1,s.1) with
    | none => simp [step,yes,found]
    | some choice =>
      obtain ⟨used,selected⟩ := pick_exact (v := choice.1) (xs := choice.2) (by simpa only [Prod.eta] using found)
      simpa [step,yes,found,update] using (cover_step (g := g) used selected)

theorem step_sublist (g : Graph) (s : Scan) : (step g s).1.Sublist s.1 := by
  cases known : s.2 <;> cases found : pick (g.1,s.1) <;>
    simp only [step,known,found,Bool.false_eq_true,ite_false,ite_true,Option.elim_none,Option.elim_some,update]
  all_goals first | exact List.Sublist.refl _ | exact List.filter_sublist

theorem step_decreases {g : Graph} {s : Scan} (differs : step g s ≠ s) : (step g s).1.length < s.1.length := by
  have known : s.2 = false := Bool.eq_false_iff.mpr (fun yes => differs (by simp [step,yes]))
  cases found : pick (g.1,s.1) with
  | none => exact (differs (by simp [step,known,found])).elim
  | some choice =>
    have used := (pick_exact (v := choice.1) (xs := choice.2) (by simpa only [Prod.eta] using found)).1
    have notMember : choice.1 ∉ (step g s).1 := by
      simp [step,known,found,update,mem_without]
    have unequal : (step g s).1 ≠ s.1 := fun eq => notMember (eq.symm ▸ used)
    exact Nat.lt_of_not_ge (fun enough => unequal ((step_sublist g s).eq_of_length_le enough))

theorem iterate_preserves (g : Graph) (fuel : Nat) (s : Scan) :
    s.2 = true ∨ CoverWithin g s.1 ↔
      ((step g)^[fuel] s).2 = true ∨ CoverWithin g ((step g)^[fuel] s).1 := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (step_preserves g s).trans (ih (step g s))

theorem iterate_fixed (g : Graph) (fuel : Nat) (s : Scan) (enough : s.1.length ≤ fuel) :
    step g ((step g)^[fuel] s) = (step g)^[fuel] s := by
  induction fuel generalizing s with
  | zero =>
    by_contra h
    have shrunk := step_decreases (g := g) (s := s) h
    omega
  | succ n ih =>
    by_cases same : step g s = s
    · rw [Function.iterate_fixed same]
      exact same
    · have shrink := step_decreases same
      rw [Function.iterate_succ_apply]
      exact ih (step g s) (by omega)

def close (q : Graph × Names) : Scan := (step q.1)^[q.2.length] (q.2,false)

theorem close_fixed (q : Graph × Names) : step q.1 (close q) = close q := iterate_fixed _ _ _ le_rfl

def finish (s : Scan) : Option Bool := if s.2 then some true else if s.1.isEmpty then some false else none

def decideGraph (q : Graph × Names) : Option Bool := finish (close q)

theorem decideGraph_exact {q : Graph × Names} {b : Bool} (found : decideGraph q = some b) :
    b = true ↔ CoverWithin q.1 q.2 := by
  have fact := iterate_preserves q.1 q.2.length (q.2,false)
  change (false = true ∨ CoverWithin q.1 q.2) ↔ (close q).2 = true ∨ CoverWithin q.1 (close q).1 at fact
  have emptyPool : ¬ CoverWithin q.1 [] := by
    rintro ⟨xs,within,nonempty,_,_⟩
    obtain ⟨x,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.not_mem_nil (within used)
  cases known : (close q).2 with
  | false =>
    have empty : (close q).1 = [] := by
      by_contra notEmpty
      simp [decideGraph,finish,known,notEmpty] at found
    simp [decideGraph,finish,known,empty] at found
    subst b
    simpa [known,empty,emptyPool] using fact.symm
  | true =>
    simp [decideGraph,finish,known] at found
    subst b
    simpa [known] using fact.symm

theorem undecided_no_pick {q : Graph × Names} (unknown : decideGraph q = none) :
    (close q).1 ≠ [] ∧ pick (q.1.1,(close q).1) = none := by
  have no : (close q).2 = false := Bool.eq_false_iff.mpr (fun yes => by simp [decideGraph,finish,yes] at unknown)
  have nonempty : (close q).1 ≠ [] := fun empty => by simp [decideGraph,finish,no,empty] at unknown
  refine ⟨nonempty,?_⟩
  cases chosen : pick (q.1.1,(close q).1) with
  | none => rfl
  | some plan =>
    have used := (pick_exact (v := plan.1) (xs := plan.2) (by simpa only [Prod.eta] using chosen)).1
    have same := congrArg Prod.fst (close_fixed q)
    change (step q.1 (close q)).1 = (close q).1 at same
    have retained : plan.1 ∈ (step q.1 (close q)).1 := same.symm ▸ used
    simp [step,no,chosen,update,mem_without] at retained

def decideWith (p : Source × Names) : Option Bool := decideGraph ((edges (p.1.1,p.2),p.1.2),p.2)

def solve (q : Source) : Option Bool :=
  if fits q.1 then
    if TwoSAT.solve q.1 then if q.2.isEmpty then some true else decideWith (q,viable q)
    else some false
  else none

theorem solve_exact {q : Source} {b : Bool} (found : solve q = some b) : b = true ↔ realizes q := by
  by_cases pass : fits q.1 = true
  · have thin : ProjectedPins.Binary q.1 := fun r used => of_decide_eq_true (List.all_eq_true.mp pass r used)
    by_cases base : TwoSAT.solve q.1 = true
    · have sat := ((TwoSAT.solve_eq_true_iff q.1).mp base).2
      by_cases empty : q.2 = []
      · obtain ⟨a,model⟩ := sat
        have yes : realizes q := ⟨a,model,by simp [empty,ConflictTransversal.Meets]⟩
        simp [solve,pass,base,empty] at found
        simp [← found,yes]
      · have answer : decideGraph (graph q,viable q) = some b := by
          simpa [solve,pass,base,empty,decideWith,graph] using found
        exact (decideGraph_exact answer).trans (cover_iff_realizes thin sat empty)
    · have impossible : ¬ realizes q := fun ⟨a,ok,_⟩ => base ((TwoSAT.solve_eq_true_iff q.1).mpr ⟨thin,⟨a,ok⟩⟩)
      simp [solve,pass,base] at found
      simp [← found,impossible]
  · simp [solve,pass] at found

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel
