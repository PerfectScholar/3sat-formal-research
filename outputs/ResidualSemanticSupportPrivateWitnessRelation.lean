import ResidualSemanticSupportPrivateWitness

namespace CanonicalResidual.SemanticSupport.PrivateWitness

open Cslib.Logic.PL
open TwoTerminal (Names localRows)

def Common (f : CNF Nat) (inside : Names) : Prop :=
  ∃ w : Nat → Bool,∀ a : Nat → Bool,
    (localRows f inside).eval (fun v => if v ∈ inside then w v else a v) = true

def ExteriorConsistent (f : CNF Nat) (inside : Names) : Prop :=
  ∀ r ∈ localRows f inside,∀ l ∈ r,l.1 ∉ inside → (l.1,!l.2) ∉ r

theorem pays_common {f : CNF Nat} {inside : Names} (paid : Pays f inside) : Common f inside := by
  obtain ⟨w,safe⟩ := paid
  refine ⟨w,fun a => (CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨l,hl,on,yes⟩ := safe r hr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [on,yes]⟩

theorem common_pays {f : CNF Nat} {inside : Names} (valid : ExteriorConsistent f inside)
    (common : Common f inside) : Pays f inside := by
  obtain ⟨w,safe⟩ := common
  refine ⟨w,?_⟩
  intro r hr
  let against (v : Nat) : Bool := !r.contains (v,true)
  obtain ⟨⟨v,b⟩,hl,value⟩ :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp (safe against) r hr)
  by_cases on : v ∈ inside
  · exact ⟨(v,b),hl,on,by simpa only [Literal.eval,ite_eq_left on] using value⟩
  · have eq : against v = b := by simpa only [Literal.eval,ite_eq_right on] using value
    cases b with
    | false =>
      have opposite : (v,true) ∉ r := valid r hr (v,false) hl on
      have hit : (v,true) ∈ r := by simpa [against] using eq
      exact (opposite hit).elim
    | true =>
      have off : (v,true) ∉ r := by simpa [against] using eq
      exact (off hl).elim

theorem common_iff_paid {f : CNF Nat} {inside : Names} (valid : ExteriorConsistent f inside) :
    Common f inside ↔ (trim f inside).Satisfiable :=
  ⟨fun h => trim_sat.mpr (common_pays valid h),fun h => pays_common (trim_sat.mp h)⟩

end CanonicalResidual.SemanticSupport.PrivateWitness
