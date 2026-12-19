import ResidualSeedAutarkyCompactRailAlias
import ResidualScopeGuardAnchorChainDecision

namespace CanonicalResidual.SeedAutarky.Compact.FrozenRails

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 16000
set_option maxHeartbeats 5300000

def impossible (o : Oracle) (v : Nat) : Bool :=
  GuardImplicationTable.precedes o (v,true) (v,false)

def frozen (g : CNF Nat) : List Nat :=
  let o := RailAlias.readBinary g
  g.distinctVars.filter (impossible o)

def pins (names : List Nat) : Clause Nat := names.map fun v => (v,false)

def payloadWith (g : CNF Nat) (names : List Nat) : CNF Nat :=
  GuardAnchorChain.remainder (pins names) g

def payload (g : CNF Nat) : CNF Nat := payloadWith g (frozen g)

def restore (names : List Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if names.contains v then false else a v

theorem impossible_exact (g : CNF Nat) (v : Nat) :
    impossible (RailAlias.readBinary g) v = true ↔
      ∀ a : Nat → Bool,(ImplicationCover.base g).eval a = true → a v = false := by
  rw [impossible,RailAlias.readBinary,GuardImplicationTable.precedes_exact (ImplicationCover.base_width g)]
  constructor
  · intro precedes a model
    cases h : a v
    · rfl
    · have no := precedes a model (by simp [Literal.eval,h])
      simp [Literal.eval,h] at no
  · intro dead a model _
    simp [Literal.eval,dead a model]

theorem frozen_fix {g : CNF Nat} {a : Nat → Bool} (model : g.eval a = true) :
    restore (frozen g) a = a := by
  have binary : (ImplicationCover.base g).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  funext v
  unfold restore
  cases h : (frozen g).contains v
  · rfl
  · have seen := List.contains_iff_mem.mp h
    exact ((impossible_exact g v).mp (List.mem_filter.mp seen).2 a binary).symm

theorem payload_avoids {g : CNF Nat} {names : List Nat} {v : Nat} (fixed : v ∈ names) :
    v ∉ (payloadWith g names).vars := by
  intro appears
  obtain ⟨r,inside,bit,lit⟩ := CNF.mem_vars.mp appears
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp inside
  have keep := (List.mem_filter.mp lit).2
  have forbidden : ((pins names).map Prod.fst).contains v = true :=
    List.contains_iff_mem.mpr (by simpa [pins,List.map_map,Function.comp_def] using fixed)
  simp only [forbidden,Bool.not_true,Bool.false_eq_true] at keep

theorem payload_width {g : CNF Nat} {names : List Nat} {n : Nat} (width : ∀ r ∈ g,r.length ≤ n) :
    ∀ r ∈ payloadWith g names,r.length ≤ n := by
  intro r hr
  obtain ⟨q,inFilter,rfl⟩ := List.mem_map.mp hr
  exact (List.length_filter_le ..).trans (width q (List.mem_filter.mp inFilter).1)

/-- Fixing the indicated names to zero restores precisely the models of the cofactor. -/
theorem payload_eval (g : CNF Nat) (names : List Nat) (a : Nat → Bool) :
    (payloadWith g names).eval a = g.eval (restore names a) := by
  have agrees : (payloadWith g names).eval (restore names a) = (payloadWith g names).eval a := by
    apply CNF.eval_congr
    intro v used
    change (if names.contains v then false else a v) = a v
    have outside : ¬ names.contains v = true :=
      fun hit => payload_avoids (List.contains_iff_mem.mp hit) used
    exact ite_eq_right outside
  have fit : GuardAnchorChain.Fits (pins names) (restore names a) := by
    intro l used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    simp [Literal.eval,restore,hv]
  have pinRows : CNF.eval (restore names a) ((pins names).map fun l => [l]) = true := by
    rw [CNF.eval_map_eq_true_iff]
    intro l used
    simpa [Clause.eval_cons,Clause.eval_nil] using fit l used
  have cond := GuardAnchorChain.condition_exact g (pins names) (restore names a)
  have lhs : (GuardAnchorChain.condition (g,pins names)).eval (restore names a) =
      (payloadWith g names).eval a := by
    rw [GuardAnchorChain.condition,CNF.eval_append,pinRows,Bool.true_and]
    exact agrees
  rw [lhs, and_iff_right fit] at cond
  exact Bool.eq_iff_iff.mpr cond

/-- Binary-forced zero is a semantic reconstruction, including joint queries on removed names. -/
theorem model_observation_iff (g : CNF Nat) (observe : (Nat → Bool) → Prop) :
    (∃ a : Nat → Bool,(payload g).eval a = true ∧ observe (restore (frozen g) a)) ↔
      ∃ a : Nat → Bool,g.eval a = true ∧ observe a := by
  constructor
  · rintro ⟨a,model,obs⟩
    exact ⟨restore (frozen g) a,(payload_eval g (frozen g) a).symm.trans model,obs⟩
  · rintro ⟨a,model,obs⟩
    refine ⟨a,?_,?_⟩
    · change (payloadWith g (frozen g)).eval a = true
      rwa [payload_eval,frozen_fix model]
    · rwa [frozen_fix model]

#print axioms impossible_exact
#print axioms frozen_fix
#print axioms payload_avoids
#print axioms payload_width
#print axioms payload_eval
#print axioms model_observation_iff

end CanonicalResidual.SeedAutarky.Compact.FrozenRails
