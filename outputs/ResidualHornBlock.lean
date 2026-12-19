import ResidualCofactorSchedule
import ResidualTernaryTable
import CslibFrontier.Computability.Complexity.Problems.HornSAT

/-! Project a designated block using its least extension conditional on the visible assignment. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.HornBlock

open Cslib.Logic.PL Cslib.Complexity

abbrev Query := CNF Nat × List Nat

def localClause (hs : List Nat) (c : Clause Nat) : Clause Nat := c.filter fun l => hs.contains l.1

def visibleTrue (hs : List Nat) (a : Assignment) (c : Clause Nat) : Bool :=
  c.any fun l => !hs.contains l.1 && l.eval a

def residual (q : Query) (a : Assignment) : CNF Nat :=
  (q.1.filter fun c => !visibleTrue q.2 a c).map (localClause q.2)

def hornCheck (f : CNF Nat) : Bool := f.all fun c => decide ((c.filter Prod.snd).length ≤ 1)

def ready (q : Query) : Bool := hornCheck (q.1.map (localClause q.2))

theorem hornCheck_iff {f : CNF Nat} : hornCheck f = true ↔ f.IsHorn := by
  simp [hornCheck,CNF.IsHorn,Clause.IsHorn]

theorem ready_iff {q : Query} : ready q = true ↔ ∀ c ∈ q.1, (localClause q.2 c).IsHorn := by
  simp [ready,hornCheck_iff,CNF.IsHorn]

theorem residual_horn {q : Query} (ok : ready q = true) (a : Assignment) : (residual q a).IsHorn := by
  intro c present
  obtain ⟨before,h,rfl⟩ := List.mem_map.mp present
  exact ready_iff.mp ok before (List.mem_filter.mp h).1

theorem residual_scope {q : Query} {a : Assignment} {v : Nat} (hv : v ∈ (residual q a).vars) : v ∈ q.2 := by
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hc
  exact List.contains_iff_mem.mp (List.mem_filter.mp hl).2

theorem propagation_rounds (q : Query) (a : Assignment) : (residual q a).numVars + 1 ≤ q.2.length + 1 := by
  apply Nat.add_le_add_right
  have subset : (residual q a).vars.toFinset ⊆ q.2.toFinset := fun _ hv =>
    List.mem_toFinset.mpr (residual_scope (List.mem_toFinset.mp hv))
  exact (Finset.card_le_card subset).trans (List.toFinset_card_le q.2)

def assemble (hs : List Nat) (a b : Assignment) : Assignment := fun v => if v ∈ hs then b v else a v

theorem agreement (hs : List Nat) (a b : Assignment) : AgreesOutside hs (assemble hs a b) a := by
  intro v hv
  simp [assemble,hv]

private theorem visibleTrue_iff {hs : List Nat} {a : Assignment} {c : Clause Nat} :
    visibleTrue hs a c = true ↔ ∃ l ∈ c, l.1 ∉ hs ∧ l.eval a = true := by
  simp [visibleTrue,List.any_eq_true]

theorem residual_exact (q : Query) (a b : Assignment) :
    (residual q a).eval b = true ↔ q.1.eval (assemble q.2 a b) = true := by
  simp only [residual,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter]
  constructor
  · intro model c hc
    apply (Clause.eval_eq_true_iff ..).mpr
    cases visible : visibleTrue q.2 a c with
    | true =>
      obtain ⟨l,hl,outside,bit⟩ := visibleTrue_iff.mp visible
      exact ⟨l,hl,by simpa [Literal.eval,assemble,outside] using bit⟩
    | false =>
      obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp (model c ⟨hc,by simp [visible]⟩)
      obtain ⟨orig,hidden⟩ := List.mem_filter.mp hl
      have inside := List.contains_iff_mem.mp hidden
      exact ⟨l,orig,by simpa [Literal.eval,assemble,inside] using bit⟩
  · intro model c hc
    obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp (model c hc.1)
    have inside : l.1 ∈ q.2 := by
      by_contra off
      have yes := visibleTrue_iff.mpr ⟨l,hl,off,by simpa [Literal.eval,assemble,off] using bit⟩
      simp [yes] at hc
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨l,List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr inside⟩,by simpa [Literal.eval,assemble,inside] using bit⟩

theorem residual_sat (q : Query) (a : Assignment) :
    (residual q a).Satisfiable ↔ project q.1.eval q.2 a = true := by
  rw [project_exact]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨assemble q.2 a b,agreement q.2 a b,(residual_exact q a b).mp hb⟩
  · rintro ⟨b,same,model⟩
    have shape : assemble q.2 a b = b := by
      funext v
      by_cases hv : v ∈ q.2
      · simp [assemble,hv]
      · simpa [assemble,hv] using (same v hv).symm
    exact ⟨b,(residual_exact q a b).mpr (shape.symm ▸ model)⟩

def witness (q : Query) (a : Assignment) : Assignment := assemble q.2 a (HornSAT.assignment (residual q a))

theorem witness_exact {q : Query} {a : Assignment} (horn : (residual q a).IsHorn) :
    q.1.eval (witness q a) = true ↔ project q.1.eval q.2 a = true := by
  change q.1.eval (assemble q.2 a (HornSAT.assignment (residual q a))) = true ↔ _
  rw [← residual_exact,residual_sat q a |>.symm]
  exact ⟨fun h => ⟨_,h⟩,HornSAT.eval_assignment_of_satisfiable horn⟩

theorem witness_le {q : Query} {a b : Assignment} (horn : (residual q a).IsHorn)
    (same : AgreesOutside q.2 b a) (model : q.1.eval b = true) (v : Nat) : witness q a v ≤ b v := by
  by_cases inside : v ∈ q.2
  · have equal : assemble q.2 a b = b := by
      funext w
      by_cases used : w ∈ q.2
      · simp [assemble,used]
      · simpa [assemble,used] using (same w used).symm
    have test := (residual_exact q a b).mpr (equal.symm ▸ model)
    simpa [witness,assemble,inside] using HornSAT.assignment_le_of_eval horn test v
  · simp [witness,assemble,inside,same v inside]

def Downward (hs : List Nat) (p : Predicate) : Prop :=
  ∀ a b, AgreesOutside hs a b → (∀ v, a v ≤ b v) → p b = true → p a = true

theorem join_downward {q : Query} {a : Assignment} {p : Predicate}
    (horn : (residual q a).IsHorn) (stable : Downward q.2 p) :
    (q.1.eval (witness q a) && p (witness q a)) = project (fun b => q.1.eval b && p b) q.2 a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,project_exact]
  constructor
  · rintro ⟨model,extra⟩
    exact ⟨witness q a,agreement q.2 a _,model,extra⟩
  · rintro ⟨b,same,model,extra⟩
    have outside : AgreesOutside q.2 (witness q a) b := fun v off =>
      (agreement q.2 a _ v off).trans (same v off).symm
    exact ⟨(witness_exact horn).mpr ((project_exact ..).mpr ⟨b,same,model⟩),
      stable _ _ outside (witness_le horn same model) extra⟩

theorem negativeCNF_downward {hs : List Nat} {f : CNF Nat}
    (negative : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ hs → l.2 = false) : Downward hs f.eval := by
  intro a b same smaller model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
  by_cases inside : l.1 ∈ hs
  · have sign := negative c hc l hl inside
    have zero : b l.1 = false := by simpa [Literal.eval,sign] using val
    have below := smaller l.1
    change a l.1 = l.2
    rw [sign]
    cases chosen : a l.1
    · rfl
    · rw [chosen,zero] at below
      exact (by decide : ¬ true ≤ false) below |>.elim
  · simpa [Literal.eval,same l.1 inside] using val

def evaluate (p : Query × TernaryTable.Sample) : Option Bool :=
  let f := residual p.1 (TernaryTable.assignment p.2)
  if hornCheck f then some (HornSAT.solve f) else none

theorem evaluate_exact (q : Query) (xs : TernaryTable.Sample) :
    evaluate (q,xs) = some true ↔ (residual q (TernaryTable.assignment xs)).IsHorn ∧
      project q.1.eval q.2 (TernaryTable.assignment xs) = true := by
  unfold evaluate
  dsimp only
  split
  · rename_i check
    rw [Option.some.injEq,HornSAT.solve_eq_true_iff,residual_sat]
  · rename_i check
    constructor
    · intro impossible
      cases impossible
    · intro h
      exact (check (hornCheck_iff.mpr h.1)).elim

theorem evaluate_of_ready {q : Query} (ok : ready q = true) (xs : TernaryTable.Sample) :
    evaluate (q,xs) = some (project q.1.eval q.2 (TernaryTable.assignment xs)) := by
  have horn := residual_horn ok (TernaryTable.assignment xs)
  simp only [evaluate,hornCheck_iff.mpr horn,ite_true,Option.some.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [HornSAT.solve_eq_true_iff,residual_sat]
  exact and_iff_right horn

end CanonicalResidual.PhaseJoin.Cofactor.HornBlock

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.witness_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.propagation_rounds
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.join_downward
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.evaluate_of_ready
