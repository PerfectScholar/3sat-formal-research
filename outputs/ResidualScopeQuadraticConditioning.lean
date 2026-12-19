import ResidualScopeQuadraticMoments
import ResidualAffineParity

/-! Cross-products become affine as soon as either endpoint is pinned. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity

def Anchored (s : Finset Nat) (a m : Nat → Bool) : Prop :=
  (∀ x ∈ s, m (atom x) = a x) ∧
    ∀ x ∈ s, ∀ y, m (pair x y) = (a x && m (atom y))

theorem anchored_interpret {s : Finset Nat} {a b : Nat → Bool} (agree : ∀ x ∈ s, b x = a x) :
    Anchored s a (interpret b) := by
  refine ⟨fun x hx => (interpret_atom b x).trans (agree x hx),fun x hx y => ?_⟩
  rw [interpret_pair,interpret_atom,agree x hx]

theorem pair_separate_atom {x y : Nat} (ne : x ≠ y) (v : Nat) : pair x y ≠ atom v := by
  simp only [pair,ne,ite_false,atom]
  omega

theorem pair_endpoints {x y u v : Nat} (xy : x ≠ y) (uv : u ≠ v)
    (same : pair x y = pair u v) : ({x,y} : Finset Nat) = {u,v} := by
  simp only [pair,xy,uv,ite_false] at same
  have code : Nat.pair (min x y) (max x y) = Nat.pair (min u v) (max u v) := by omega
  have names := congrArg Nat.unpair code
  rw [Nat.unpair_pair,Nat.unpair_pair] at names
  calc
    ({x,y} : Finset Nat) = {min x y,max x y} := by
      rcases le_total x y with h | h
      · simp [min_eq_left h,max_eq_right h]
      · simp [min_eq_right h,max_eq_left h,Finset.pair_comm]
    _ = {min u v,max u v} := by rw [(Prod.mk.inj names).1,(Prod.mk.inj names).2]
    _ = {u,v} := by
      rcases le_total u v with h | h
      · simp [min_eq_left h,max_eq_right h]
      · simp [min_eq_right h,max_eq_left h,Finset.pair_comm]

theorem holds_congr {e : AffineEquation Nat} {a b : Nat → Bool}
    (eq : ∀ v ∈ e.vars, a v = b v) : e.Holds a ↔ e.Holds b := by
  simp only [AffineEquation.Holds]
  rw [List.map_congr_left eq]

/-- Independent odd pivots permit a simultaneous completion preserving frozen coordinates. -/
theorem private_pivot_completion (sys : XORSAT.System) (base : Nat → Bool) (frozen : Nat → Prop)
    (local_ : ∀ e ∈ sys,
      (e.Holds base ∧ ∀ v ∈ e.vars, frozen v) ∨
      ∃ p, XORSAT.coefficient e.vars p = true ∧ ¬ frozen p ∧
        ∀ q ∈ sys, q ≠ e → p ∉ q.vars) :
    ∃ m : Nat → Bool, sys.Holds m ∧ ∀ v, frozen v → m v = base v := by
  classical
  induction sys with
  | nil => exact ⟨base,by simp [AffineSystem.Holds],fun _ _ => rfl⟩
  | cons e tail ih =>
    have tailData (q) (used : q ∈ tail) :
        (q.Holds base ∧ ∀ v ∈ q.vars, frozen v) ∨
        ∃ p, XORSAT.coefficient q.vars p = true ∧ ¬frozen p ∧
          ∀ r ∈ tail, r ≠ q → p ∉ r.vars := by
      rcases local_ q (List.mem_cons_of_mem _ used) with pinned | ⟨p,odd,free,apart⟩
      · exact Or.inl pinned
      · exact Or.inr ⟨p,odd,free,fun r hr diff => apart r (List.mem_cons_of_mem _ hr) diff⟩
    obtain ⟨got,oks,fixed⟩ := ih tailData
    rcases local_ e List.mem_cons_self with ⟨done,kept⟩ | ⟨p,odd,free,apart⟩
    · have own := (holds_congr (fun v hv => fixed v (kept v hv))).mpr done
      exact ⟨got,fun q hq => (List.mem_cons.mp hq).elim (fun h => h.symm ▸ own) (oks q),fixed⟩
    · let read := ((e.vars.filter (· ≠ p)).map got).sum
      let m := Function.update got p (read + e.rhs)
      have own : e.Holds m := by
        apply (AffineCertificate.fix_holds p (read + e.rhs) e got).mp
        show read = e.rhs + XORSAT.coefficient e.vars p * (read + e.rhs)
        rw [odd]
        generalize read = z
        generalize e.rhs = b
        cases z <;> cases b <;> decide
      refine ⟨m,fun q hq => ?_,fun v hv => ?_⟩
      · by_cases same : q = e
        · exact same.symm ▸ own
        · have old := oks q ((List.mem_cons.mp hq).resolve_left same)
          apply (holds_congr (a := m) (b := got) (fun v hv => ?_)).mpr old
          have ne : v ≠ p := fun h => apart q hq same (h ▸ hv)
          exact Function.update_of_ne ne _ _
      · have ne : v ≠ p := fun eq => free (eq ▸ hv)
        exact (Function.update_of_ne ne _ _).trans (fixed v hv)

end CanonicalResidual.NAE.QuadraticMoments
