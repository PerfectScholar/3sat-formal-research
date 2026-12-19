import ResidualTwoTerminalPhaseNative

/-! A phase-preserving extension whose connections use a free variable. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL

def ports : Ends := (0,1)
def anchor : Nat := 2
def salt : Nat := 3

def sourceName (v : Nat) : Nat := 2 * v + 4
def leafName (v : Nat) : Nat := 2 * v + 5

def roots (f : CNF Nat) : Names := [salt,sourceName 0,sourceName 1] ++ f.distinctVars.map sourceName

def widen : Clause Nat → CNF Nat
  | [l] => [[l,(salt,false)],[l,(salt,true)]]
  | r => [r]

def payload (f : CNF Nat) : CNF Nat := (f.relabel sourceName).flatMap widen

def xorRows (v : Nat) : CNF Nat :=
  [[(v,true),(anchor,true),(leafName v,false)],[(v,true),(anchor,false),(leafName v,true)],
   [(v,false),(anchor,true),(leafName v,true)],[(v,false),(anchor,false),(leafName v,false)]]

def spokes (f : CNF Nat) : CNF Nat := (roots f).flatMap xorRows

def copyRows (p v : Nat) : CNF Nat :=
  [[(p,false),(v,true),(salt,false)],[(p,false),(v,true),(salt,true)],
   [(p,true),(v,false),(salt,false)],[(p,true),(v,false),(salt,true)]]

def privateRows (f : CNF Nat) : CNF Nat := payload f ++ spokes f

def protect (f : CNF Nat) : CNF Nat := privateRows f ++ copyRows 0 (sourceName 0) ++ copyRows 1 (sourceName 1)

theorem root_kind {f : CNF Nat} {v : Nat} (hv : v ∈ roots f) : v = salt ∨ ∃ w, v = sourceName w := by
  simp only [roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with (rfl | rfl | rfl) | hv
  · exact .inl rfl
  · exact .inr ⟨0,rfl⟩
  · exact .inr ⟨1,rfl⟩
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact .inr ⟨w,rfl⟩

theorem root_lower {f : CNF Nat} {v : Nat} (hv : v ∈ roots f) : 3 ≤ v := by
  rcases root_kind hv with rfl | ⟨_,rfl⟩
  · decide
  · simp [sourceName]

theorem widen_view {r s : Clause Nat} (h : r ∈ widen s) :
    (r = s ∧ s.length ≠ 1) ∨ ∃ l : Literal Nat, ∃ b : Bool, s = [l] ∧ r = [l,(salt,b)] := by
  cases s with
  | nil => exact .inl ⟨List.mem_singleton.mp h,by decide⟩
  | cons l ls =>
    cases ls with
    | nil =>
      simp only [widen,List.mem_cons,List.not_mem_nil,or_false] at h
      exact h.elim (fun h => .inr ⟨l,false,rfl,h⟩) (fun h => .inr ⟨l,true,rfl,h⟩)
    | cons m ms => exact .inl ⟨List.mem_singleton.mp h,by simp⟩

private theorem widen_eval (a : Nat → Bool) (r : Clause Nat) : (widen r).eval a = r.eval a := by
  cases r with
  | nil => simp [widen,CNF.eval_cons]
  | cons l ls =>
    cases ls with
    | nil => cases h : a salt <;> simp [widen,CNF.eval_cons,Clause.eval_cons,Literal.eval,h]
    | cons m ms => simp [widen,CNF.eval_cons]

theorem payload_eval (f : CNF Nat) (a : Nat → Bool) : (payload f).eval a = true ↔ f.eval (a ∘ sourceName) = true := by
  rw [payload,CNF.eval_flatMap_eq_true_iff,← CNF.eval_relabel]
  simp only [widen_eval,CNF.eval_eq_true_iff]

theorem xor_eval (u : Nat) (a : Nat → Bool) : (xorRows u).eval a = true ↔ a (leafName u) = (a u != a anchor) := by
  cases h₀ : a u <;> cases h₁ : a anchor <;> cases ht : a (leafName u) <;>
    simp only [xorRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,ht] <;> decide

theorem copy_eval (p v : Nat) (a : Nat → Bool) : (copyRows p v).eval a = true ↔ a p = a v := by
  cases hp : a p <;> cases hv : a v <;> cases h : a salt <;>
    simp only [copyRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hp,hv,h] <;> decide

private theorem protect_eval (f : CNF Nat) (a : Nat → Bool) :
    (protect f).eval a = true ↔ f.eval (a ∘ sourceName) = true ∧
      (∀ v ∈ roots f, a (leafName v) = (a v != a anchor)) ∧
      a 0 = a (sourceName 0) ∧ a 1 = a (sourceName 1) := by
  simp only [protect,privateRows,spokes,CNF.eval_append,Bool.and_eq_true,
    payload_eval,CNF.eval_flatMap_eq_true_iff,xor_eval,copy_eval]
  tauto

private theorem leaf_injective : Function.Injective leafName := by
  intro x y same
  unfold leafName at same
  omega

theorem protected_phase_with_anchor (f : CNF Nat) (a b value : Bool) :
    (∃ σ : Nat → Bool, (protect f).eval σ = true ∧ σ 0 = a ∧ σ 1 = b ∧ σ anchor = value) ↔
      ∃ σ : Nat → Bool, f.eval σ = true ∧ σ 0 = a ∧ σ 1 = b := by
  constructor
  · rintro ⟨σ,model,left,right,_⟩
    obtain ⟨base,_,p,q⟩ := (protect_eval f σ).mp model
    exact ⟨σ ∘ sourceName,base,p.symm.trans left,q.symm.trans right⟩
  · rintro ⟨σ,model,left,right⟩
    let base (v : Nat) : Bool := if v = 0 then a else if v = 1 then b else if v = anchor then value else
      if 4 ≤ v ∧ v % 2 = 0 then σ ((v-4)/2) else false
    let output (v : Nat) := base v != value
    let σ' := Function.extend leafName output base
    have off (v : Nat) (fresh : ∀ w, leafName w ≠ v) : σ' v = base v :=
      Function.extend_apply' _ _ _ (fun ⟨w,eq⟩ => fresh w eq)
    have atSource (v : Nat) : σ' (sourceName v) = σ v := by
      have away : ∀ w, leafName w ≠ sourceName v := by intro w; unfold leafName sourceName; omega
      rw [off _ away]
      have h₀ : sourceName v ≠ 0 := by unfold sourceName; omega
      have h₁ : sourceName v ≠ 1 := by unfold sourceName; omega
      have h₂ : sourceName v ≠ anchor := by unfold sourceName anchor; omega
      have lower : 4 ≤ sourceName v := by unfold sourceName; omega
      have even : sourceName v % 2 = 0 := by unfold sourceName; omega
      have orig : (sourceName v - 4) / 2 = v := by unfold sourceName; omega
      simp [base,h₀,h₁,h₂,lower,even,orig]
    have at0 : σ' 0 = a := (off 0 (by intro w; unfold leafName; omega)).trans rfl
    have at1 : σ' 1 = b := (off 1 (by intro w; unfold leafName; omega)).trans rfl
    have hub : σ' anchor = value := by
      rw [off anchor (by intro w; unfold leafName anchor; omega)]
      simp [base,anchor]
    refine ⟨σ',(protect_eval f σ').mpr ⟨?_,?_,at0.trans (left.symm.trans (atSource 0).symm),
      at1.trans (right.symm.trans (atSource 1).symm)⟩,at0,at1,hub⟩
    · rw [show σ' ∘ sourceName = σ from funext atSource]
      exact model
    · intro v hv
      have gate : σ' (leafName v) = (base v != value) := congrFun (Function.extend_comp leaf_injective output base) v
      have away : ∀ w, leafName w ≠ v := by
        intro w
        rcases root_kind hv with rfl | ⟨x,rfl⟩
        · unfold leafName salt
          omega
        · unfold leafName sourceName
          omega
      rw [hub,off _ away,gate]

theorem protected_phase (f : CNF Nat) (a b : Bool) :
    (∃ σ : Nat → Bool, (protect f).eval σ = true ∧ σ 0 = a ∧ σ 1 = b) ↔
      ∃ σ : Nat → Bool, f.eval σ = true ∧ σ 0 = a ∧ σ 1 = b := by
  constructor
  · rintro ⟨σ,model,left,right⟩
    exact (protected_phase_with_anchor f a b (σ anchor)).mp ⟨σ,model,left,right,rfl⟩
  · intro input
    obtain ⟨σ,model,left,right,_⟩ := (protected_phase_with_anchor f a b false).mpr input
    exact ⟨σ,model,left,right⟩

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.protected_phase
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.protected_phase_with_anchor
