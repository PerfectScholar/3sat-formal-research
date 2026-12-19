import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityRelayRules

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay

open SignedSharing (Form Source)
open Merge (Edges)
open Cslib.Logic.PL Cslib.Complexity

abbrev DirectedWalk (es : Edges) := Relation.ReflTransGen (fun u v : Nat => (u,v) ∈ es)

theorem follow {es : Edges} {x y : Nat} {P : Nat → Prop} (path : DirectedWalk es x y) (seed : P x)
    (step : ∀ u v,(u,v) ∈ es → P u → P v) : P y := by
  induction path with
  | refl => exact seed
  | tail _ near prior => exact step _ _ near prior

def directedFormula (es : Edges) : CNF Nat := es.map fun e => Merge.edgeClause e.1 e.2

private theorem clause_value (u v : Nat) (a : Nat → Bool) :
    (Merge.edgeClause u v).eval a = true ↔ (a u = true → a v = true) := by
  cases h : a u <;> cases j : a v <;>
    simp [Merge.edgeClause,h,j,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem directed_eval (es : Edges) (a : Nat → Bool) :
    (directedFormula es).eval a = true ↔ ∀ u v,(u,v) ∈ es → a u = true → a v = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all u v h
    exact (clause_value u v a).mp (all _ (List.mem_map_of_mem h))
  · intro all c hc
    obtain ⟨⟨u,v⟩,h,rfl⟩ := List.mem_map.mp hc
    exact (clause_value u v a).mpr (all u v h)

private theorem direct_arc {es : Edges} {u v : Nat} (listed : (u,v) ∈ es) :
    (directedFormula es).Implies (u,true) (v,true) := by
  refine ⟨Merge.edgeClause u v,List.mem_map_of_mem listed,?_,?_,?_⟩ <;>
    simp [Merge.edgeClause,Std.Sat.Literal.negate]

theorem reachable_exact {es : Edges} {p x : Nat} (loop : (p,p) ∈ es) :
    (x,true) ∈ TwoSAT.reach (directedFormula es) (p,true) ↔ DirectedWalk es p x := by
  have live : ((p,true) : Literal Nat).1 ∈ (directedFormula es).vars := CNF.mem_vars.mpr
    ⟨Merge.edgeClause p p,List.mem_map_of_mem loop,true,by simp [Merge.edgeClause]⟩
  rw [TwoSAT.mem_reach_iff (ℓ₀ := (p,true)) live]
  constructor
  · intro path
    classical
    let a (y : Nat) := Decidable.decide (DirectedWalk es p y)
    have valid : (directedFormula es).eval a = true := (directed_eval ..).mpr
      (fun _ _ edge on => decide_eq_true ((of_decide_eq_true on).tail edge))
    have yes : a p = true := decide_eq_true (Relation.ReflTransGen.refl)
    exact of_decide_eq_true (CNF.eval_of_reach valid path yes)
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ edge prior => exact prior.tail (direct_arc edge)

def liveAt (f : Form) (p : Nat) : Clause Nat :=
  TwoSAT.reach (directedFormula (transitions f p)) (p,true)

def foundAt (f : Form) (p : Nat) : Edges :=
  (((liveAt f p).filter fun l => l.2 && p != l.1).map fun l => (p,l.1)).dedup

theorem found_exact {f : Form} {p u v : Nat} : (u,v) ∈ foundAt f p ↔
    u = p ∧ p ≠ v ∧ DirectedWalk (transitions f p) p v := by
  have loop : (p,p) ∈ transitions f p := List.mem_cons_self
  constructor
  · intro found
    obtain ⟨⟨x,b⟩,kept,eq⟩ := List.mem_map.mp (List.mem_dedup.mp found)
    have sameRoot : u = p := (congrArg Prod.fst eq).symm
    have sameTarget : x = v := congrArg Prod.snd eq
    obtain ⟨live,yes⟩ := List.mem_filter.mp kept
    have bits : b = true ∧ p ≠ x := by
      simpa only [Bool.and_eq_true,bne_iff_ne] using yes
    obtain rfl := bits.1
    subst x
    exact ⟨sameRoot,bits.2,(reachable_exact (x := v) loop).mp live⟩
  · rintro ⟨same,apart,path⟩
    subst u
    have live : (v,true) ∈ liveAt f p := (reachable_exact (x := v) loop).mpr path
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(v,true),List.mem_filter.mpr ⟨live,by simp [apart]⟩,rfl⟩)

def proposals (f : Form) : Edges :=
  (Pivot.names f).dedup.flatMap (foundAt f)

theorem proposals_exact {f : Form} {p x : Nat} : (p,x) ∈ proposals f ↔
    p ∈ Pivot.names f ∧ p ≠ x ∧ DirectedWalk (transitions f p) p x := by
  constructor
  · intro found
    obtain ⟨root,used,hit⟩ := List.mem_flatMap.mp found
    obtain ⟨rfl,apart,path⟩ := found_exact.mp hit
    exact ⟨List.mem_dedup.mp used,apart,path⟩
  · rintro ⟨used,apart,path⟩
    exact List.mem_flatMap.mpr ⟨p,List.mem_dedup.mpr used,found_exact.mpr ⟨rfl,apart,path⟩⟩

theorem proposals_sound {f : Form} {p x : Nat} (hit : (p,x) ∈ proposals f)
    {a : Nat → Bool} (model : Source f a) : a p = a x := by
  apply follow (P := fun y => a p = a y) (proposals_exact.mp hit).2.2 rfl
  intro u v edge prior
  rcases transition_cases edge with ⟨_,rfl⟩ | ⟨_,known⟩ | later
  · rfl
  · exact recognizes_source known model
  · exact later.sound model prior

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
