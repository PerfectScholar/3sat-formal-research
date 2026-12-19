import ResidualSignedChoiceReuse
import ResidualSignedIncidenceCoreDensity
import Mathlib.Combinatorics.Hall.Basic

/-! Saturating the variable side of the unsigned matching on the duplicate-free core. -/
namespace CanonicalResidual.SignedChoice

open Cslib.Logic.PL
open ChoiceCapacity (Matching used)
open scoped BigOperators

set_option maxHeartbeats 1050000

abbrev Active (f : CNF Nat) := {v : Nat // v ∈ f.distinctVars.toFinset}

def nameRows (f : CNF Nat) (v : Active f) : Finset (RowIndex f) :=
  Finset.univ.filter (fun i => v.val ∈ f[i.val].map Prod.fst)

private def hits (pool : Finset (Literal Nat)) (r : Clause Nat) : Bool :=
  r.any (fun l => decide (l ∈ pool))

private theorem hits_exact {pool : Finset (Literal Nat)} {r : Clause Nat} :
    hits pool r = true ↔ ∃ l ∈ r,l ∈ pool := by
  simp [hits,List.any_eq_true]

private theorem restricted_mass (pool : Finset (Literal Nat)) (f : CNF Nat)
    (width : ∀ r ∈ f,r.length ≤ 3) :
    (∑ l ∈ pool, AutarkyProfile.occurrences f l) ≤ 3*(f.filter (hits pool)).length := by
  induction f with
  | nil => simp [AutarkyProfile.occurrences]
  | cons r tail ih =>
    have one (l : Literal Nat) : AutarkyProfile.occurrences (r :: tail) l =
        (if l ∈ r then 1 else 0) + AutarkyProfile.occurrences tail l := by
      by_cases used : l ∈ r <;> simp [AutarkyProfile.occurrences,used,Nat.add_comm]
    have rowBound : (pool.filter (fun l => l ∈ r)).card ≤ 3 := by
      have subset : pool.filter (fun l => l ∈ r) ⊆ r.toFinset :=
        fun _ hl => List.mem_toFinset.mpr (Finset.mem_filter.mp hl).2
      exact ((Finset.card_le_card subset).trans (List.toFinset_card_le r)).trans (width r List.mem_cons_self)
    have tailBound := ih (fun r hr => width r (List.mem_cons_of_mem _ hr))
    simp_rw [one]
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const_nat (fun _ _ => rfl),mul_one]
    cases test : hits pool r
    · have none : pool.filter (fun l => l ∈ r) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨inside,here⟩ := Finset.mem_filter.mp hl
        have impossible := hits_exact.mpr ⟨l,here,inside⟩
        rw [test] at impossible
        contradiction
      simpa [test,none] using tailBound
    · simp [test]
      omega

private theorem row_filter_count (f : CNF Nat) (test : Clause Nat → Bool) :
    ((Finset.univ : Finset (RowIndex f)).filter (fun i => test f[i.val] = true)).card =
      (f.filter test).length := by
  let idx := List.finRange f.length
  let keep (i : RowIndex f) := test f[i.val]
  have all : idx.toFinset = Finset.univ := by
    ext i
    simp [idx]
  have col : (idx.filter keep).Nodup := (List.nodup_finRange _).filter _
  have card : ((Finset.univ : Finset (RowIndex f)).filter (fun i => keep i = true)).card =
      (idx.filter keep).length := by
    rw [← all,← List.toFinset_filter idx keep,List.toFinset_card_of_nodup col]
  have same : (idx.map f.get).filter test = (idx.filter keep).map f.get := by
    rw [List.filter_map]
    rfl
  rw [List.map_get_finRange] at same
  rw [same,List.length_map]
  exact card

theorem variable_hall {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (signs : ∀ v ∈ f.distinctVars, ∀ b : Bool,2 ≤ AutarkyProfile.occurrences f (v,b))
    (s : Finset (Active f)) : s.card ≤ (s.biUnion (nameRows f)).card := by
  let vars := s.image Subtype.val
  let pool := vars.product (Finset.univ : Finset Bool)
  have card : pool.card = 2*s.card := by
    have value : pool.card = vars.card * (Finset.univ : Finset Bool).card := Finset.card_product vars Finset.univ
    have boolSize : (Finset.univ : Finset Bool).card = 2 := by decide
    simpa only [vars,Finset.card_image_of_injective _ Subtype.val_injective,boolSize,Nat.mul_comm] using value
  have lower : (∑ l ∈ pool, 2) ≤ ∑ l ∈ pool, AutarkyProfile.occurrences f l := by
    apply Finset.sum_le_sum
    intro l hl
    have belongs := (Finset.mem_product.mp hl).1
    obtain ⟨v,_,same⟩ := Finset.mem_image.mp belongs
    exact signs l.1 (List.mem_toFinset.mp (same ▸ v.property)) l.2
  have above := restricted_mass pool f width
  have same : s.biUnion (nameRows f) =
      (Finset.univ : Finset (RowIndex f)).filter (fun i => hits pool f[i.val] = true) := by
    ext i
    simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,whereAt⟩
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp (Finset.mem_filter.mp whereAt).2
      exact hits_exact.mpr ⟨l,hl,Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨v,hv,eq.symm⟩,Finset.mem_univ _⟩⟩
    · intro present
      obtain ⟨l,hl,inside⟩ := hits_exact.mp present
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp inside).1
      exact ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,List.mem_map.mpr ⟨l,hl,eq.symm⟩⟩⟩
  rw [same,row_filter_count]
  have combined := lower.trans above
  rw [Finset.sum_const_nat (fun _ _ => rfl),card] at combined
  omega

theorem matching_uses_all {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (signs : ∀ v ∈ f.distinctVars, ∀ b : Bool,2 ≤ AutarkyProfile.occurrences f (v,b)) :
    ∃ m : Matching (system f), m.colors = f.distinctVars.toFinset ∧ Largest m := by
  classical
  obtain ⟨row,distinct,offered⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (nameRows f)).mp (variable_hall width signs)
  have someLit (v : Active f) : ∃ l ∈ f[(row v).val],l.1 = v.val :=
    List.mem_map.mp ((Finset.mem_filter.mp (offered v)).2)
  choose lit listed names using someLit
  let m : Matching (system f) := ⟨f.distinctVars.toFinset,row,lit,distinct,listed,names⟩
  refine ⟨m,rfl,fun other => ?_⟩
  apply Finset.card_le_card
  intro v hv
  let label := other.option ⟨v,hv⟩
  let owner := other.row ⟨v,hv⟩
  have paid : label ∈ f[owner.val] := other.offered ⟨v,hv⟩
  have point : label.1 = v := other.correct ⟨v,hv⟩
  exact List.mem_toFinset.mpr (point ▸ CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨f[owner.val],List.getElem_mem owner.isLt,label.2,by simpa using paid⟩))

theorem core_budget_exact {f : CNF Nat} (shape : HornPair.LinearThree f) :
    let g := TwoTerminal.SignedIncidence.Components.duplicateFreePad f
    solveWithin (g.length - g.numVars) g = true ↔ g.Satisfiable := by
  let g := TwoTerminal.SignedIncidence.Components.duplicateFreePad f
  have linear := TwoTerminal.SignedIncidence.Components.duplicateFreePad_linear shape
  obtain ⟨matching,all,maximum⟩ := matching_uses_all
    (f := g) (fun r hr => (linear.1 r hr).1.le)
    (fun _ hv b => TwoTerminal.SignedIncidence.Components.retained_count hv b)
  have count : matching.colors.card = g.numVars := by
    rw [all,List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars]
  exact solveWithin_exact maximum (by rw [count])

end CanonicalResidual.SignedChoice
