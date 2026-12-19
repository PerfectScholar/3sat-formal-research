import ResidualChoiceFrontierMajorityValueSplitMerge
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! The graph tests use binary equality clauses and two sets of unary conditions. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge

open Cslib.Logic.PL Cslib.Complexity

def edgeClause (u v : Nat) : Clause Nat := [(u,false),(v,true)]
def edgePair (p : Nat × Nat) : CNF Nat := [edgeClause p.1 p.2,edgeClause p.2 p.1]
def edgeCNF (es : Edges) : CNF Nat := es.flatMap edgePair
def unit (bit : Bool) (u : Nat) : Clause Nat := [(u,bit)]

def pinned (es : Edges) (left right : List Nat) : CNF Nat :=
  left.map (unit true) ++ right.map (unit false) ++ edgeCNF es

private theorem pair_clause_eval (p : Nat × Nat) (a : Nat → Bool) :
    (edgePair p).eval a = true ↔ a p.1 = a p.2 := by
  cases u : a p.1 <;> cases v : a p.2 <;>
    simp [edgePair,edgeClause,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v]

private theorem unit_eval (bit : Bool) (u : Nat) (a : Nat → Bool) :
    (unit bit u).eval a = true ↔ a u = bit := by
  simp [unit,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem pinned_exact (es : Edges) (left right : List Nat) (a : Nat → Bool) :
    (pinned es left right).eval a = true ↔
      (∀ u ∈ left,a u = true) ∧ (∀ v ∈ right,a v = false) ∧ ∀ p ∈ es,a p.1 = a p.2 := by
  have localUnits (names : List Nat) (b : Bool) :
      CNF.eval a (names.map (unit b)) = true ↔ ∀ v ∈ names,a v = b := by
    rw [CNF.eval_eq_true_iff]
    constructor
    · exact fun h v hv => (unit_eval b v a).mp (h _ (List.mem_map_of_mem hv))
    · intro h row used
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact (unit_eval b v a).mpr (h v hv)
  have graph :
      (edgeCNF es).eval a = true ↔ ∀ p ∈ es,a p.1 = a p.2 := by
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro h p hp
      apply (pair_clause_eval p a).mp
      exact (CNF.eval_eq_true_iff ..).mpr (fun c hc => h c (List.mem_flatMap.mpr ⟨p,hp,hc⟩))
    · intro h c hc
      obtain ⟨p,hp,fromPair⟩ := List.mem_flatMap.mp hc
      exact (CNF.eval_eq_true_iff ..).mp ((pair_clause_eval p a).mpr (h p hp)) c fromPair
  simp only [pinned,CNF.eval_append,Bool.and_eq_true,localUnits,graph,and_assoc]

theorem pinned_rank (es : Edges) (left right : List Nat) : ∀ c ∈ pinned es left right,c.length ≤ 2 := by
  intro c used
  rcases List.mem_append.mp used with tips | wire
  · rcases List.mem_append.mp tips with leftTip | rightTip
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp leftTip
      exact show 1 ≤ 2 by decide
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp rightTip
      exact show 1 ≤ 2 by decide
  · obtain ⟨p,_,fromPair⟩ := List.mem_flatMap.mp wire
    simp only [edgePair,List.mem_cons,List.not_mem_nil,or_false] at fromPair
    rcases fromPair with rfl | rfl <;> exact le_rfl

theorem pinned_no_walk (es : Edges) (left right : List Nat) :
    (pinned es left right).Satisfiable ↔ ¬ ∃ u ∈ left,∃ v ∈ right,Walk es u v := by
  constructor
  · rintro ⟨a,valid⟩ ⟨u,hu,v,hv,path⟩
    obtain ⟨on,off,same⟩ := (pinned_exact es left right a).mp valid
    have arcEq {x y : Nat} (h : Arc es x y) : a x = a y :=
      h.elim (fun h' => same (x,y) h') (fun h' => (same (y,x) h').symm)
    have eq : a u = a v := walk_eq a (fun _ _ arc => arcEq arc) path
    have impossible := ((on u hu).symm.trans eq).trans (off v hv)
    contradiction
  · intro safe
    classical
    let reaches (v : Nat) := ∃ u ∈ left,Walk es u v
    refine ⟨fun x => decide (reaches x),(pinned_exact es left right _).mpr ⟨?_,?_,?_⟩⟩
    · intro u hu
      exact decide_eq_true ⟨u,hu,.refl⟩
    · intro v hv
      exact decide_eq_false (fun ⟨u,hu,path⟩ => safe ⟨u,hu,v,hv,path⟩)
    · rintro ⟨u,v⟩ near
      have same : reaches u ↔ reaches v := by
        constructor
        · rintro ⟨x,hx,path⟩
          exact ⟨x,hx,path.tail (.inl near)⟩
        · rintro ⟨x,hx,path⟩
          exact ⟨x,hx,path.tail (.inr near)⟩
      simp [same]

theorem solve_pinned_iff (es : Edges) (left right : List Nat) :
    TwoSAT.solve (pinned es left right) = true ↔ ¬ ∃ u ∈ left,∃ v ∈ right,Walk es u v := by
  rw [TwoSAT.solve_eq_true_iff,and_iff_right (pinned_rank es left right)]
  exact pinned_no_walk es left right

def connected (es : Edges) (u v : Nat) : Bool := !TwoSAT.solve (pinned es [u] [v])

theorem connected_exact (es : Edges) (u v : Nat) :
    connected es u v = true ↔ Walk es u v := by
  classical
  have hit : TwoSAT.solve (pinned es [u] [v]) = true ↔ ¬ Walk es u v := by
    simpa using solve_pinned_iff es [u] [v]
  have fail : connected es u v = true ↔ ¬ TwoSAT.solve (pinned es [u] [v]) = true := by
    unfold connected
    cases TwoSAT.solve (pinned es [u] [v]) <;> simp
  exact fail.trans ((not_congr hit).trans not_not)

def keepFalse (ns on : List Nat) : List Nat := ns.filter fun v => !on.contains v

def fixedFormula (f : Form) (on : List Nat) : CNF Nat :=
  pinned (falseEdges (edges f) on.contains) (keepFalse (starts f) on) (keepFalse (ends f) on)

def liftTest (f : Form) (on : List Nat) : Bool :=
  !(f.contains []) && TwoSAT.solve (fixedFormula f on)

theorem liftTest_exact (f : Form) (on : List Nat) :
    liftTest f on = true ↔ Lifts f on.contains := by
  rw [lifts_iff, liftTest, Bool.and_eq_true]
  have empty : (!(f.contains [])) = true ↔ [] ∉ f := by simp
  rw [empty, fixedFormula,solve_pinned_iff]
  simp [Collision,keepFalse,List.mem_filter,and_assoc,and_left_comm,and_comm]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge
