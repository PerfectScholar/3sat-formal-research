import ResidualSeedAutarkyCompactNative

namespace CanonicalResidual.SeedAutarky.Compact

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AutarkyWidth (Autarky NonemptyAutarky ThreeAutarky)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

/-- The domain contains exactly the variables belonging to at least one live autarky. -/
def ExactDomain (f : CNF Nat) (names : List Nat) : Prop :=
  ∀ v, v ∈ names ↔ ∃ (d : Finset Nat) (a : Nat → Bool),
    v ∈ d ∧ d ⊆ f.vars.toFinset ∧ Autarky f d a

theorem domain_nonempty_iff {f : CNF Nat} {names : List Nat} (exactNames : ExactDomain f names) :
    names ≠ [] ↔ NonemptyAutarky f := by
  constructor
  · intro ne
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨d,a,member,live,safe⟩ := (exactNames v).mp hv
    exact ⟨d,a,live,⟨v,member⟩,safe⟩
  · rintro ⟨d,a,live,⟨v,hv⟩,safe⟩ empty
    exact List.not_mem_nil ((exactNames v).mpr ⟨d,a,hv,live,safe⟩ |> fun h => empty ▸ h)

theorem P_eq_NP_of_total_exact_domain {find : CNF Nat → List Nat}
    (cost : ComputableInPolyTime find encCNF (encList encNat))
    (total : ∀ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) → ExactDomain f (find f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply AutarkyWidth.threeAutarky_npComplete.P_eq_NP_of_mem_P _ enc
  let test (f : CNF Nat) := (f.all fun r => decide (r.length ≤ 3)) && !(find f).isEmpty
  refine ⟨test,bool_and' (computableInPolyTime_all_length_le 3)
    (bool_not.comp ((listIsEmpty' encNat).comp cost)),?_⟩
  intro f
  change ((∀ r ∈ f, r.length ≤ 3) ∧ NonemptyAutarky f) ↔ test f = true
  have guard : (f.all fun r => decide (r.length ≤ 3)) = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [List.all_eq_true]
  unfold test
  rw [Bool.and_eq_true,guard]
  apply and_congr_right
  intro width
  rw [← domain_nonempty_iff (total f width)]
  simp

theorem P_eq_NP_of_scan_total
    (ready : ∀ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) → ∃ names, scan f = some names)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let find (f : CNF Nat) := (scan f).getD []
  have cost : ComputableInPolyTime find encCNF (encList encNat) := by
    refine (optionElimWithInput (body := fun (_ : CNF Nat) names => names)
      scan_poly (const []) (snd encCNF (encList encNat))).of_enc_eq ?_
    intro f
    cases h : scan f <;> simp [find,h]
  apply P_eq_NP_of_total_exact_domain cost _ enc
  intro f width v
  obtain ⟨names,hit⟩ := ready f width
  simpa only [find,hit,Option.getD_some] using scan_names_exact hit v

#print axioms domain_nonempty_iff
#print axioms P_eq_NP_of_total_exact_domain
#print axioms P_eq_NP_of_scan_total

end CanonicalResidual.SeedAutarky.Compact
