import ResidualBorrowedStarProjectionSolver
import CslibFrontier.Logics.Propositional.CNF.Restrict
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.List
import SignedPropagationSubstitution

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

abbrev Rows := CNF Nat
abbrev Clause' := Clause Nat

def mentions (v : Nat) (r : Clause') : Bool := r.any fun lit => lit.1 == v

def static (f : Rows) (v : Nat) : Rows := f.filter fun r => !mentions v r

def affected (f : Rows) (v : Nat) : Rows := f.filter (mentions v)

def tidy (f : Rows) : Rows :=
  CNF.Sparsification.normalize (f.filter fun r => !SignedPropagationSubstitution.tautology r)

def covered (base : Rows) (p q : Clause') : Bool :=
  base.any fun r => r.all fun lit => p.contains lit || q.contains lit

/-- Test covering clauses before materializing a candidate concatenation. -/
def join (base p q : Rows) : Rows :=
  p.flatMap fun r => (q.filter fun s => !covered base r s).map (fun s => r ++ s)

def candidate (f : Rows) (v : Nat) : Rows :=
  let base := tidy (static f v)
  let changing := affected f v
  let negative := tidy (changing.restrict v false)
  let positive := tidy (changing.restrict v true)
  base ++ tidy (join base negative positive)

def narrow (f : Rows) : Bool := f.all fun r => decide (r.length ≤ 3)

def attempt (f : Rows) (v : Nat) : Option Rows :=
  if narrow f && f.vars.contains v then
    let g := candidate f v
    if narrow g && decide (g.length ≤ f.length) then some g else none
  else none

theorem mentions_exact (v : Nat) (r : Clause') : mentions v r = true ↔ ∃ b, (v,b) ∈ r := by
  constructor
  · intro seen
    obtain ⟨⟨x,b⟩,used,eq⟩ := List.any_eq_true.mp seen
    have name : x = v := beq_iff_eq.mp eq
    exact ⟨b,name ▸ used⟩
  · rintro ⟨b,used⟩
    exact List.any_eq_true.mpr ⟨(v,b),used,by simp⟩

theorem narrow_exact (f : Rows) : narrow f = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
  simp [narrow,List.all_eq_true]

theorem tidy_eval (f : Rows) (a : Nat → Bool) : (tidy f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  unfold tidy
  rw [← CNF.sat_toClauseSet_iff,CNF.Sparsification.sat_toClauseSet_normalize_iff]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    cases taut : SignedPropagationSubstitution.tautology r
    · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨used,by simp [taut]⟩)
    · exact SignedPropagationSubstitution.tautology_true r a taut
  · intro model
    exact (CNF.eval_eq_true_iff ..).mpr
      (fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)

theorem tidy_literal {f : Rows} {r : Clause'} {l : Literal Nat}
    (used : r ∈ tidy f) (hl : l ∈ r) : ∃ p ∈ f,l ∈ p := by
  have sub : tidy f <+ ((f.filter fun r => !SignedPropagationSubstitution.tautology r).map CNF.Sparsification.dedup) :=
    (CNF.Sparsification.reduce_sublist _).trans (CNF.Sparsification.dedupClauses_sublist _)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (sub.subset used)
  exact ⟨p,(List.mem_filter.mp hp).1,CNF.Sparsification.mem_dedup.mp hl⟩

theorem covered_exact (base : Rows) (p q : Clause') :
    covered base p q = true ↔ ∃ r ∈ base, ∀ lit ∈ r, lit ∈ p ++ q := by
  simp [covered,List.any_eq_true,List.all_eq_true,List.mem_append]

private theorem covered_eval {base : Rows} {p q : Clause'} {a : Nat → Bool} (model : base.eval a = true)
    (hit : covered base p q = true) : Clause.eval a (p ++ q) = true := by
  obtain ⟨r,hr,sub⟩ := (covered_exact ..).mp hit
  obtain ⟨lit,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨lit,sub lit hl,yes⟩

theorem joined_mem {base p q : Rows} {r : Clause'} :
    r ∈ join base p q ↔ ∃ l ∈ p, ∃ t ∈ q, covered base l t = false ∧ l ++ t = r := by
  simp only [join,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.not_eq_true',and_assoc]

private theorem has_false_row {f : Rows} {a : Nat → Bool} (no : f.eval a ≠ true) :
    ∃ r ∈ f, r.eval a = false := by
  by_contra! full
  apply no
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  cases eval : r.eval a
  · exact (full r used eval).elim
  · rfl

private theorem appended_clause_eval (a : Nat → Bool) (p q : Clause') :
    Clause.eval a (p ++ q) = true ↔ p.eval a = true ∨ q.eval a = true := by
  constructor
  · intro on
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp on
    exact (List.mem_append.mp hl).elim
      (fun h => Or.inl ((Clause.eval_eq_true_iff ..).mpr ⟨l,h,yes⟩))
      (fun h => Or.inr ((Clause.eval_eq_true_iff ..).mpr ⟨l,h,yes⟩))
  · rintro (on | on)
    · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp on
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_append_left _ hl,yes⟩
    · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp on
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_append_right _ hl,yes⟩

theorem join_eval_exact {base p q : Rows} {a : Nat → Bool} (model : base.eval a = true) :
    (join base p q).eval a = true ↔ p.eval a = true ∨ q.eval a = true := by
  constructor
  · intro all
    by_cases yes : p.eval a = true
    · exact Or.inl yes
    · apply Or.inr
      by_contra no
      obtain ⟨r,hr,rf⟩ := has_false_row yes
      obtain ⟨s,hs,sf⟩ := has_false_row no
      have pairTrue : Clause.eval a (r ++ s) = true := by
        cases hit : covered base r s
        · exact (CNF.eval_eq_true_iff ..).mp all _ (joined_mem.mpr ⟨r,hr,s,hs,hit,rfl⟩)
        · exact covered_eval model hit
      rw [appended_clause_eval,rf,sf] at pairTrue
      contradiction
  · intro sat
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨l,hl,t,ht,_,rfl⟩ := joined_mem.mp used
    rw [appended_clause_eval]
    exact sat.imp (fun yes => (CNF.eval_eq_true_iff ..).mp yes l hl)
      (fun yes => (CNF.eval_eq_true_iff ..).mp yes t ht)

private theorem partition_eval (f : Rows) (v : Nat) (a : Nat → Bool) :
    f.eval a = true ↔ (static f v).eval a = true ∧ (affected f v).eval a = true := by
  constructor
  · intro all
    have holds := (CNF.eval_eq_true_iff ..).mp all
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => holds r (List.mem_filter.mp hr).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => holds r (List.mem_filter.mp hr).1)⟩
  · rintro ⟨keep,moved⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases seen : mentions v r
    · exact (CNF.eval_eq_true_iff ..).mp keep _ (List.mem_filter.mpr ⟨hr,by simp [seen]⟩)
    · exact (CNF.eval_eq_true_iff ..).mp moved _ (List.mem_filter.mpr ⟨hr,seen⟩)

private theorem static_excludes {f : Rows} {v : Nat} {r : Clause'} {l : Literal Nat}
    (hr : r ∈ static f v) (used : l ∈ r) : l.1 ≠ v := by
  intro same
  have about : mentions v r = true :=
    List.any_eq_true.mpr ⟨l,used,beq_iff_eq.mpr same⟩
  have notSeen := (List.mem_filter.mp hr).2
  rw [about] at notSeen
  contradiction

private theorem static_eval_update (f : Rows) (v : Nat) (a : Nat → Bool) (b : Bool) :
    (static f v).eval (Function.update a v b) = (static f v).eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  have row (r : Clause') (hr : r ∈ static f v) :
      r.eval (Function.update a v b) = true ↔ r.eval a = true := by
    simp only [Clause.eval_eq_true_iff]
    exact ⟨fun ⟨l,hl,hlit⟩ => ⟨l,hl,by rwa [Function.update_of_ne (static_excludes hr hl)] at hlit⟩,
      fun ⟨l,hl,hlit⟩ => ⟨l,hl,by rwa [Function.update_of_ne (static_excludes hr hl)]⟩⟩
  exact ⟨fun src r hr => (row r hr).mp (src r hr),fun src r hr => (row r hr).mpr (src r hr)⟩

/-- The accepted or rejected cost decision is separate from exact existential elimination. -/
theorem candidate_exact (f : Rows) (v : Nat) (a : Nat → Bool) :
    (candidate f v).eval a = true ↔ ∃ b : Bool, f.eval (Function.update a v b) = true := by
  constructor
  · intro model
    unfold candidate at model
    rw [CNF.eval_append,Bool.and_eq_true_iff] at model
    obtain ⟨base,joined⟩ := model
    have branch := (join_eval_exact base).mp (by simpa only [tidy_eval] using joined)
    have common : (static f v).eval a = true := by simpa only [tidy_eval] using base
    rcases branch with n | p
    · refine ⟨false,(partition_eval f v _).mpr ⟨?_,?_⟩⟩
      · rwa [static_eval_update]
      · simpa only [tidy_eval,CNF.eval_restrict] using n
    · refine ⟨true,(partition_eval f v _).mpr ⟨?_,?_⟩⟩
      · rwa [static_eval_update]
      · simpa only [tidy_eval,CNF.eval_restrict] using p
  · rintro ⟨b,model⟩
    obtain ⟨base,rest⟩ := (partition_eval f v _).mp model
    have common : (tidy (static f v)).eval a = true := by rwa [tidy_eval,← static_eval_update _ _ _ b]
    have alt : (tidy ((affected f v).restrict v false)).eval a = true ∨
        (tidy ((affected f v).restrict v true)).eval a = true := by
      cases b
      · exact Or.inl (by simpa only [tidy_eval,CNF.eval_restrict] using rest)
      · exact Or.inr (by simpa only [tidy_eval,CNF.eval_restrict] using rest)
    unfold candidate
    rw [CNF.eval_append,Bool.and_eq_true_iff]
    exact ⟨common,by rw [tidy_eval]; exact (join_eval_exact common).mpr alt⟩

private theorem candidate_literal {f : Rows} {v : Nat} {r : Clause'} {l : Literal Nat}
    (hr : r ∈ candidate f v) (hl : l ∈ r) : l.1 ≠ v ∧ ∃ p ∈ f,l ∈ p := by
  rcases List.mem_append.mp hr with was | new
  · obtain ⟨p,used,hp⟩ := tidy_literal was hl
    exact ⟨static_excludes used hp,p,(List.mem_filter.mp used).1,hp⟩
  · obtain ⟨p,used,hp⟩ := tidy_literal new hl
    obtain ⟨left,hlx,right,hrx,_,rfl⟩ := joined_mem.mp used
    rcases List.mem_append.mp hp with neg | pos
    · obtain ⟨src,inside,hs⟩ := tidy_literal hlx neg
      obtain ⟨line,hl',_,rfl⟩ := CNF.mem_restrict.mp inside
      exact ⟨CNF.fst_ne_of_mem_restrict inside hs,line,(List.mem_filter.mp hl').1,(List.mem_filter.mp hs).1⟩
    · obtain ⟨src,inside,hs⟩ := tidy_literal hrx pos
      obtain ⟨line,hl',_,rfl⟩ := CNF.mem_restrict.mp inside
      exact ⟨CNF.fst_ne_of_mem_restrict inside hs,line,(List.mem_filter.mp hl').1,(List.mem_filter.mp hs).1⟩

theorem candidate_support (f : Rows) (v : Nat) : (candidate f v).vars ⊆ f.vars ∧ v ∉ (candidate f v).vars := by
  refine ⟨?_,?_⟩
  · intro x h
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
    obtain ⟨_,p,hp,seen⟩ := candidate_literal hr hl
    exact CNF.mem_vars.mpr ⟨p,hp,b,seen⟩
  · intro h
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
    exact (candidate_literal hr hl).1 rfl

theorem attempt_details {f g : Rows} {v : Nat} (hit : attempt f v = some g) :
    narrow f = true ∧ v ∈ f.vars ∧ narrow g = true ∧ g.length ≤ f.length ∧ g = candidate f v := by
  unfold attempt at hit
  split at hit
  next first =>
    dsimp only at hit
    split at hit
    next accept =>
      have equal := (Option.some.inj hit).symm
      subst g
      exact ⟨(Bool.and_eq_true_iff.mp first).1,by simpa using (Bool.and_eq_true_iff.mp first).2,
        (Bool.and_eq_true_iff.mp accept).1,of_decide_eq_true (Bool.and_eq_true_iff.mp accept).2,rfl⟩
    next => contradiction
  next => contradiction

theorem attempt_threeSAT {f g : Rows} {v : Nat} (hit : attempt f v = some g) :
    g ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  obtain ⟨prior,_,now,_,rfl⟩ := attempt_details hit
  change (∀ r ∈ candidate f v,r.length ≤ 3) ∧ (candidate f v).Satisfiable ↔
      (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  rw [and_iff_right ((narrow_exact _).mp now),and_iff_right ((narrow_exact _).mp prior)]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,model⟩ := (candidate_exact f v a).mp ha
    exact ⟨_,model⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,(candidate_exact f v a).mpr ⟨a v,?_⟩⟩
    rwa [Function.update_eq_self_iff.mpr rfl]

#print axioms covered_exact
#print axioms join_eval_exact
#print axioms candidate_exact
#print axioms candidate_support
#print axioms attempt_details
#print axioms attempt_threeSAT

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination
