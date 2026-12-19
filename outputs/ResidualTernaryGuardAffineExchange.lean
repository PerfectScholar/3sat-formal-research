import ResidualTernaryGuardFeedbackNative
import ResidualAffineWidthTwoNative
import ResidualSemanticSupportParityCatalogNative

/-! Exchange short consequences between a binary frame and a retained affine system. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineWidthTwo (supports alternatives)
open SemanticJointPivot (Binary)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact)

abbrev Eqn := AffineEquation Nat
abbrev Equations := XORSAT.System

def render (e : Eqn) : Form :=
  match e.vars with
  | [] => if e.rhs then [[]] else []
  | [x] => [[(x,e.rhs)]]
  | [x,y] => [[(x,false),(y,!e.rhs)],[(x,true),(y,e.rhs)]]
  | _ => []

theorem render_exact {e : Eqn} (short : e.vars.length ≤ 2) (a : Assignment) :
    (render e).eval a = true ↔ e.Holds a := by
  rcases e with ⟨vs,p⟩
  rcases vs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · cases p <;> simp [render,AffineEquation.Holds,Bool.zero_eq_false]
  · simp [render,AffineEquation.Holds,CNF.eval_cons,Clause.eval_cons,Literal.eval]
  · cases p <;> cases hx : a x <;> cases hy : a y <;>
      simp [render,AffineEquation.Holds,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.add_eq_xor,hx,hy]
  · simp at short

def candidates (ns : Names) : Equations := (supports ns).flatMap alternatives

theorem candidates_short {ns : Names} {e : Eqn} (seen : e ∈ candidates ns) : e.vars.length ≤ 2 := by
  obtain ⟨xs,hm,he⟩ := List.mem_flatMap.mp seen
  have h : e.vars = xs := by
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> rfl
  rw [h]
  rcases List.mem_cons.mp hm with rfl | rest
  · decide
  rcases List.mem_append.mp rest with one | two
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp one
    simp
  · obtain ⟨_,_,pair⟩ := List.mem_flatMap.mp two
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp pair
    simp

theorem pair_candidate {ns : Names} {x y : Nat} (hx : x ∈ ns) (hy : y ∈ ns) (p : Bool) :
    (AffineEquation.mk [x,y] p) ∈ candidates ns := by
  refine List.mem_flatMap.mpr ⟨[x,y],List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩)),?_⟩
  cases p <;> simp [alternatives]

def fromBinary (ns : Names) (g : Form) : Equations :=
  (candidates ns).filter fun e => JointPivot.implies (g,render e)

theorem fromBinary_exact {g : Form} (short : Binary g) {ns : Names} {e : Eqn} :
    e ∈ fromBinary ns g ↔ e ∈ candidates ns ∧ ∀ a, g.eval a = true → e.Holds a := by
  simp only [fromBinary,List.mem_filter]
  apply and_congr_right
  intro inside
  rw [JointPivot.implies_spec _ _ short]
  exact ⟨fun h a ha => (render_exact (candidates_short inside) a).mp (h a ha),
    fun h a ha => (render_exact (candidates_short inside) a).mpr (h a ha)⟩

def oppositePins (r : Clause Nat) : Equations := r.map fun l => ⟨[l.1],!l.2⟩

theorem oppositePins_exact (r : Clause Nat) (a : Assignment) :
    (oppositePins r).Holds a ↔ r.eval a = false := by
  have opposite (v : Nat) (b : Bool) : a v = !b ↔ a v ≠ b := by cases a v <;> cases b <;> decide
  rw [Bool.eq_false_iff]
  change _ ↔ ¬ (r.eval a = true)
  rw [Clause.eval_eq_true_iff]
  push Not
  simp only [oppositePins,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact ⟨fun h l hl => (opposite l.1 l.2).mp (h l hl),
    fun h l hl => (opposite l.1 l.2).mpr (h l hl)⟩

def affineImplies (s : Equations) (r : Clause Nat) : Bool :=
  !XORSAT.solve (oppositePins r ++ s)

theorem affineImplies_exact (s : Equations) (r : Clause Nat) :
    affineImplies s r = true ↔ ∀ a, s.Holds a → r.eval a = true := by
  rw [affineImplies,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ XORSAT.solve (oppositePins r ++ s) = true) ↔ _
  rw [XORSAT.solve_eq_true_iff]
  simp only [XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_append]
  constructor
  · intro no a model
    cases h : r.eval a
    · exact (no ⟨a,(oppositePins_exact r a).mpr h,model⟩).elim
    · rfl
  · intro entails bad
    obtain ⟨a,h,ha⟩ := bad
    exact Bool.false_ne_true (((oppositePins_exact r a).mp h).symm.trans (entails a ha))

def extend (ns : Names) (e : Equations) (g : Form) : Equations := e ++ fromBinary ns g

theorem extend_exact {ns : Names} {e : Equations} {g : Form} (short : Binary g) {a : Assignment}
    (hg : g.eval a = true) : (extend ns e g).Holds a ↔ e.Holds a := by
  simp only [extend,AffineSystem.Holds,List.forall_mem_append]
  exact ⟨And.left,fun ha => ⟨ha,fun q hq => ((fromBinary_exact short).mp hq).2 a hg⟩⟩

def exchange (pool : Form) (g : Form) (e : Equations) : Form :=
  pool.filter fun r => g.contains r || affineImplies e r

theorem exchange_sublist {pool g : Form} {e : Equations} (bound : g.Sublist pool) :
    g.Sublist (exchange pool g e) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨g,bound,(List.filter_eq_self.mpr ?_).symm⟩
  exact fun r hr => Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hr))

theorem exchange_exact {pool g : Form} {e : Equations} (bound : g.Sublist pool) (a : Assignment)
    (ha : g.eval a = true → e.Holds a) : (exchange pool g e).eval a = true ↔ g.eval a = true := by
  constructor
  · intro yes
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r ((exchange_sublist (e := e) bound).subset hr)
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2 with old | added
    · exact (CNF.eval_eq_true_iff ..).mp yes r (List.contains_iff_mem.mp old)
    · exact (affineImplies_exact e r).mp added a (ha yes)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange
