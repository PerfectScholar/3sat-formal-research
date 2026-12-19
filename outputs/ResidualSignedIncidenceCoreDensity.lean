import ResidualSignedIncidenceCoreHardness

namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib.Logic.PL
open scoped BigOperators

set_option maxHeartbeats 850000

private theorem occurrence_sum (pool : Finset (Literal Nat)) (f : CNF Nat)
    (only : ∀ r ∈ f,∀ l ∈ r,l ∈ pool) (size : ∀ r ∈ f,r.toFinset.card = 3) :
    (∑ l ∈ pool, AutarkyProfile.occurrences f l) = 3*f.length := by
  induction f with
  | nil => simp [AutarkyProfile.occurrences]
  | cons r tail ih =>
    have perLiteral (l : Literal Nat) : AutarkyProfile.occurrences (r :: tail) l =
        (if l ∈ r then 1 else 0) + AutarkyProfile.occurrences tail l := by
      by_cases belongs : l ∈ r <;> simp [AutarkyProfile.occurrences,belongs,Nat.add_comm]
    have rowOnly (l : Literal Nat) (hl : l ∈ r) : l ∈ pool := only r List.mem_cons_self l hl
    have rSet : pool.filter (fun l => l ∈ r) = r.toFinset := by
      ext l
      simp only [Finset.mem_filter,List.mem_toFinset]
      exact ⟨And.right,fun hl => ⟨rowOnly l hl,hl⟩⟩
    have one : (∑ l ∈ pool, (if l ∈ r then 1 else 0 : Nat)) = 3 := by
      rw [← Finset.sum_filter,rSet,Finset.sum_const_nat (fun _ _ => rfl),size r List.mem_cons_self]
    simp_rw [perLiteral]
    rw [Finset.sum_add_distrib,one,ih
      (fun q hq => only q (List.mem_cons_of_mem _ hq)) (fun q hq => size q (List.mem_cons_of_mem _ hq))]
    simp [Nat.mul_succ,Nat.add_comm]

theorem row_incidence_density {f : CNF Nat} (shape : HornPair.LinearThree f)
    (twice : ∀ v ∈ f.distinctVars,∀ b : Bool, 2 ≤ AutarkyProfile.occurrences f (v,b)) :
    4*f.numVars ≤ 3*f.length := by
  let pool := f.distinctVars.toFinset.product (Finset.univ : Finset Bool)
  have only (r : Clause Nat) (hr : r ∈ f) (l : Literal Nat) (hl : l ∈ r) : l ∈ pool := by
    have active := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩)
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr active,Finset.mem_univ _⟩
  have size (r : Clause Nat) (hr : r ∈ f) : r.toFinset.card = 3 := by
    have ⟨width,names⟩ := shape.1 r hr
    have exactImage : DistinctSupports.support r = r.toFinset.image Prod.fst := by
      ext v
      simp [DistinctSupports.support,List.mem_map]
    have few := List.toFinset_card_le r
    have many : (DistinctSupports.support r).card ≤ r.toFinset.card := by
      rw [exactImage]
      exact Finset.card_image_le
    omega
  have card : pool.card = 2*f.numVars := by
    have productCount : pool.card = f.distinctVars.toFinset.card * (Finset.univ : Finset Bool).card :=
      Finset.card_product f.distinctVars.toFinset Finset.univ
    have two : (Finset.univ : Finset Bool).card = 2 := by decide
    simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars,two,Nat.mul_comm]
      using productCount
  have lower : (∑ l ∈ pool, (2 : Nat)) ≤ (∑ l ∈ pool, AutarkyProfile.occurrences f l) := by
    apply Finset.sum_le_sum
    intro l hl
    exact twice l.1 (List.mem_toFinset.mp (Finset.mem_product.mp hl).1) l.2
  rw [Finset.sum_const_nat (fun _ _ => rfl),card,occurrence_sum pool f only size] at lower
  omega

theorem duplicateFreePad_matching_deficit {f : CNF Nat} (shape : HornPair.LinearThree f) :
    (duplicateFreePad f).numVars ≤ 3*((duplicateFreePad f).length - (duplicateFreePad f).numVars) := by
  have density := row_incidence_density (duplicateFreePad_linear shape) (fun _ hv b => retained_count hv b)
  omega

theorem representative_range_bound {f : CNF Nat} {n : Nat} (pick : Fin n → Nat)
    (unique : Function.Injective pick) (used : ∀ i, pick i ∈ f.distinctVars) : n ≤ f.numVars := by
  have included : (Finset.univ.image pick) ⊆ f.distinctVars.toFinset := by
    intro v seen
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp seen
    exact List.mem_toFinset.mpr (used i)
  have size := Finset.card_le_card included
  simpa only [Finset.card_image_of_injective _ unique,Finset.card_univ,Fintype.card_fin,
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using size

theorem duplicateFreePad_requires_reuse {f : CNF Nat} (shape : HornPair.LinearThree f)
    (pick : Fin (duplicateFreePad f).length → Nat)
    (used : ∀ i, pick i ∈ (duplicateFreePad f).distinctVars) :
    (duplicateFreePad f).numVars ≤ 3*((duplicateFreePad f).length - (Finset.univ.image pick).card) := by
  have included : (Finset.univ.image pick) ⊆ (duplicateFreePad f).distinctVars.toFinset := by
    intro v seen
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp seen
    exact List.mem_toFinset.mpr (used i)
  have cardinal := Finset.card_le_card included
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] at cardinal
  have deficit := duplicateFreePad_matching_deficit shape
  omega

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
