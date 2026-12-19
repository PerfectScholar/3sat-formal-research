import ResidualNAEQuadraticCliqueNarrowTable
import ResidualNAEQuadraticCliqueEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand

set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

private theorem pair_endpoints {α : Type} {xs : List α} {p : α × α} (h : p ∈ pairs xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [pairs,tails] at h
  | cons x xs ih =>
    rw [pairs_cons,List.mem_append] at h
    rcases h with left | right
    · obtain ⟨y,seen,rfl⟩ := List.mem_map.mp left
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ seen⟩
    · exact ⟨List.mem_cons_of_mem _ (ih right).1,List.mem_cons_of_mem _ (ih right).2⟩

theorem promised_edge_band {factor : Nat} {e : Energy} (h : Promised factor e) :
    ∃ b : Nat, 0 < b ∧ ∀ r ∈ e.2,
      2*(b : Int)^2 ≤ r.2 ∧ (factor : Int)^2*r.2 ≤ 2*((factor : Int)+1)^2*(b : Int)^2 := by
  obtain ⟨b,ds,rfl,positive,tight⟩ := h
  have weight (v : VertexWeight) (inside : v ∈ indexed (shift b ds)) :
      b ≤ v.2 ∧ factor*v.2 ≤ (factor+1)*b := by
    have val : v.2 ∈ shift b ds := by
      simpa [indexed,List.map_map,Function.comp_def] using List.mem_map_of_mem (f := Prod.snd) inside
    obtain ⟨d,seen,eq⟩ := List.mem_map.mp val
    change b+d = v.2 at eq
    rw [← eq,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (tight d seen).le _⟩
  refine ⟨b,by omega,?_⟩
  intro r seen
  change r ∈ (pairs (indexed (shift b ds))).map weightedRow at seen
  obtain ⟨p,inside,rfl⟩ := List.mem_map.mp seen
  obtain ⟨l,r⟩ := pair_endpoints inside
  have wl := weight p.1 l
  have wr := weight p.2 r
  have small : (b : Int)*(b : Int) ≤ (p.1.2 : Int)*(p.2.2 : Int) := by
    exact_mod_cast Nat.mul_le_mul wl.1 wr.1
  have big : ((factor : Int)*(p.1.2 : Int))*((factor : Int)*(p.2.2 : Int)) ≤
      (((factor : Int)+1)*(b : Int))*(((factor : Int)+1)*(b : Int)) := by
    exact_mod_cast Nat.mul_le_mul wl.2 wr.2
  constructor
  · change 2*(b : Int)^2 ≤ 2*(p.1.2 : Int)*(p.2.2 : Int)
    nlinarith only [small]
  · change (factor : Int)^2*(2*(p.1.2 : Int)*(p.2.2 : Int)) ≤ _
    convert mul_le_mul_of_nonneg_left big (show 0 ≤ (2 : Int) by decide) using 1 <;> ring

def powers : Nat → List Nat
  | 0 => []
  | n+1 => 2^n :: powers n

@[simp] theorem powers_length (n : Nat) : (powers n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powers,ih]

theorem powers_sum (n : Nat) : (powers n).sum + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powers,List.sum_cons,pow_succ]
    omega

private theorem powers_represent (n t : Nat) (bound : t < 2^n) :
    ∃ selected : List Nat, selected.Sublist (powers n) ∧ selected.sum = t := by
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at bound
    exact ⟨[],List.Sublist.slnil,by simpa using (show 0 = t by omega)⟩
  | succ n ih =>
    by_cases low : t < 2^n
    · obtain ⟨ys,inside,eq⟩ := ih t low
      exact ⟨ys,inside.cons _,eq⟩
    · have less : t-2^n < 2^n := by rw [pow_succ] at bound; omega
      obtain ⟨ys,inside,eq⟩ := ih (t-2^n) less
      refine ⟨2^n :: ys,inside.cons_cons _,?_⟩
      simp only [List.sum_cons,eq]
      omega

theorem balanced_mass_explosion (n t : Nat) (bound : t < 2^n) :
    (n,t) ∈ table (grid (2*n) ((pad (powers n)).sum)) (pad (powers n)) := by
  obtain ⟨ys,inside,eq⟩ := powers_represent n t bound
  have count : ys.length ≤ n := by simpa using inside.length_le
  let zeros := List.replicate (n-ys.length) 0
  have fits : zeros.Sublist (List.replicate (powers n).length 0) :=
    (List.replicate_sublist_replicate 0).mpr (by simp)
  refine (table_exact (by simp) (le_refl _) (n,t)).mpr ⟨ys++zeros,inside.append fits,Prod.ext ?_ ?_⟩
  · simp [zeros,Nat.add_sub_of_le count]
  · simp [zeros,List.sum_replicate,eq]

theorem balanced_table_card (n : Nat) :
    2^n ≤ ((table (grid (2*n) ((pad (powers n)).sum)) (pad (powers n))).filter
      (fun p => p.1 == n)).length := by
  let encoded := (List.range (2^n)).map (fun t => (n,t))
  let balanced := ((table (grid (2*n) ((pad (powers n)).sum)) (pad (powers n))).filter
    (fun p => p.1 == n))
  have distinct : encoded.Nodup := List.nodup_range.map (fun _ _ eq => congrArg Prod.snd eq)
  have includes : encoded ⊆ balanced := by
    intro p seen
    obtain ⟨t,tiny,rfl⟩ := List.mem_map.mp seen
    simp only [List.mem_range] at tiny
    exact List.mem_filter.mpr ⟨balanced_mass_explosion n t tiny,beq_self_eq_true n⟩
  simpa [encoded,balanced] using distinct.length_le_of_subset includes

private def baseline : Nat := 2^80
private def yesWeights : List Nat := shift baseline [0,0,0,1,3,4]
private def noWeights : List Nat := shift baseline [0,1,1,1,1,4]

private def summary (xs : List Nat) : Nat × Nat × Nat × Nat × Option Bool × Option Bool × Option Bool :=
  let ds := deviations xs
  (ds.length,ds.sum,ds.foldl max 0,(grid ds.length ds.sum).length,
    fast (partitionEnergy xs),decideWeights 1 xs,decideWeights 2 xs)

#eval (summary yesWeights,summary noWeights)

theorem matched_band_controls :
    summary yesWeights = (6,8,4,63,none,none,some true) ∧
      summary noWeights = (6,8,4,63,none,none,some false) := by
  constructor <;> rfl

#print axioms promised_edge_band
#print axioms powers_sum
#print axioms balanced_mass_explosion
#print axioms balanced_table_card
#print axioms matched_band_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand
