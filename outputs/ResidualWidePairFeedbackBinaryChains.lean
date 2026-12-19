import ResidualWidePairConditionalFeedback

/-! A projection of the first batch can be checked without running unrelated
denials. Once a chain is present in the binary frame the endpoint denial stays
infeasible, even when no separate endpoint clause was ever recorded. -/
namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width check_model)
open TwoClauseConsequences (denial)
open CachedDenials (viable)
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 1750000
set_option maxRecDepth 17000

theorem round_one_exact {f deck : CNF Nat} {q : Clause Nat} :
    q ∈ atRound (f,deck) 1 ↔ q ∈ deck ∧
      viable (GuardImplicationTable.build (base f)) q = true ∧ refutes (residual f q) = true := by
  rw [show atRound (f,deck) 1 = step (f,deck) [] from atRound_succ (f,deck) 0]
  simp [step_exact,augmented]

theorem step_project {f small large old : CNF Nat} (sub : small ⊆ large) :
    step (f,small) old = small.filter (fun q => (step (f,large) old).contains q) := by
  change small.filter (fun q => old.contains q || (fresh (f,small) old).contains q) = _
  apply List.filter_congr
  intro q used
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,List.contains_iff_mem,fresh_exact,step_exact,used,sub used,true_and]
  tauto

theorem round_one_project {f small large : CNF Nat} (sub : small ⊆ large) :
    atRound (f,small) 1 = small.filter (fun q => (atRound (f,large) 1).contains q) := by
  rw [show atRound (f,small) 1 = step (f,small) [] from atRound_succ (f,small) 0,
    show atRound (f,large) 1 = step (f,large) [] from atRound_succ (f,large) 0]
  exact step_project sub

def edge (l r : Lit) : Clause Nat := [l.negate,r]

def Links (f : CNF Nat) (l r : Lit) : Prop := edge l r ∈ f

private theorem under_link {f : CNF Nat} {l r : Lit} {a : Nat → Bool}
    (model : f.eval a = true) (inFrame : Links f l r) (hl : a l.1 = l.2) :
    a r.1 = r.2 := by
  have yes := (CNF.eval_eq_true_iff ..).mp model _ inFrame
  obtain ⟨v,s⟩ := l
  cases s <;> simpa [Links,edge,Clause.eval,Literal.eval,Std.Sat.Literal.negate,hl] using yes

theorem path_model {f : CNF Nat} {l r : Lit} (path : Relation.ReflTransGen (Links f) l r)
    {a : Nat → Bool} (model : f.eval a = true) (start : a l.1 = l.2) : a r.1 = r.2 := by
  induction path with
  | refl => exact start
  | tail _ link ih => exact under_link model link ih

private theorem cannot_both_signs (a : Nat → Bool) (l : Lit)
    (yes : a l.1 = l.2) (no : a l.negate.1 = l.negate.2) : False := by
  obtain ⟨v,s⟩ := l
  cases s <;> simp_all [Std.Sat.Literal.negate]

theorem binary_path_blocks {f : CNF Nat} {l r : Lit}
    (path : Relation.ReflTransGen (Links (base f)) l r) :
    viable (GuardImplicationTable.build (base f)) (edge l r) = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨a,model,holds⟩ := (check_model (base_width f) (denial (edge l r))).mp live
  have pinList : denial (edge l r) = [l,r.negate] := by
    simp [edge,denial]
  rw [pinList] at holds
  exact cannot_both_signs a r (path_model path model (holds l (by simp))) (holds r.negate (by simp))

theorem no_revive {f g : CNF Nat} (sub : f ⊆ g) {q : Clause Nat}
    (dead : viable (GuardImplicationTable.build (base f)) q = false) :
    viable (GuardImplicationTable.build (base g)) q = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨a,model,holds⟩ := (check_model (base_width g) (denial q)).mp live
  have earlier : (base f).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨src,width⟩ := List.mem_filter.mp hr
    exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mpr ⟨sub src,width⟩)
  have initial : viable (GuardImplicationTable.build (base f)) q = true :=
    (check_model (base_width f) (denial q)).mpr ⟨a,earlier,holds⟩
  exact Bool.false_ne_true (dead.symm.trans initial)

theorem dead_query {p : Problem} {old : CNF Nat} {q : Clause Nat}
    (dead : viable (GuardImplicationTable.build (base (augmented p old))) q = false)
    (r : CNF Nat) : (q,some r) ∉ queries p old := by
  intro seen
  obtain ⟨test,_,eq⟩ := List.mem_map.mp seen
  have key : test = q := congrArg Prod.fst eq
  subst test
  have reply := congrArg Prod.snd eq
  change (if viable (GuardImplicationTable.build (base (augmented p old))) q then
    some (residual (augmented p old) q) else none) = some r at reply
  rw [dead] at reply
  cases reply

theorem permanent_skip {p : Problem} {i : Nat} {q : Clause Nat}
    (absent : q ∉ atRound p i)
    (dead : viable (GuardImplicationTable.build (base (augmented p (atRound p i)))) q = false) (later : Nat) :
    q ∉ atRound p (i+later) ∧
      viable (GuardImplicationTable.build (base (augmented p (atRound p (i+later))))) q = false := by
  induction later with
  | zero => exact ⟨absent,dead⟩
  | succ j ih =>
    rw [Nat.add_succ,atRound_succ]
    have keep := keeps (atRound_sublist p (i+j))
    have sub : augmented p (atRound p (i+j)) ⊆ augmented p (step p (atRound p (i+j))) := by
      intro row used
      exact List.mem_append.mp used |>.elim (List.mem_append_left _) fun old =>
        List.mem_append_right _ (keep.subset old)
    refine ⟨fun hit => ?_,no_revive sub ih.2⟩
    rcases (step_exact.mp hit).2 with old | ready
    · exact ih.1 old
    · exact Bool.false_ne_true (ih.2.symm.trans ready.1)

theorem recorded_chain_blocks {p : Problem} {i : Nat} {l r : Lit}
    (chain : Relation.ReflTransGen (Links (atRound p i)) l r) :
    viable (GuardImplicationTable.build (base (augmented p (atRound p i)))) (edge l r) = false := by
  apply binary_path_blocks
  refine Relation.ReflTransGen.mono ?_ l r chain
  intro u v joined
  exact List.mem_filter.mpr ⟨List.mem_append_right _ joined,rfl⟩

theorem recorded_chain_skips {p : Problem} {i : Nat} {l r : Lit}
    (chain : Relation.ReflTransGen (Links (atRound p i)) l r)
    (absent : edge l r ∉ atRound p i) (later : Nat) :
    edge l r ∉ atRound p (i+later) ∧
      viable (GuardImplicationTable.build (base (augmented p (atRound p (i+later))))) (edge l r) = false :=
  permanent_skip absent (recorded_chain_blocks chain) later

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains
