import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairBoundaryProfile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List BigOperators

set_option maxHeartbeats 2000000

def oppositePins (v : Nat) : Bool := v == 0

def hubMargin (xs : List Nat) (selected : Nat) : CutMargin :=
  (1-(xs.sum : Int)+2*selected,1+(xs.sum : Int)-2*selected)

private theorem opposite_margin (xs : List Nat) (s : Nat → Bool) (left : s 0 = true) (right : s 1 = false) :
    margins (hubNetwork xs) s = hubMargin xs (chosenItems xs s).sum := by
  have different : s 0 ≠ s 1 := by simp [left,right]
  have cap := opposite_hubs_capacity xs s different
  have a : mass (hubNetwork xs).1 s = xs.sum+1+2*(chosenItems xs s).sum := by
    change mass (hubDemand xs) s = _
    rw [hub_mass]
    simp [left,right]
  have b : mass (hubNetwork xs).1 (fun v => !s v) = xs.sum+1+2*(chosenItems xs (fun v => !s v)).sum := by
    change mass (hubDemand xs) (fun v => !s v) = _
    rw [hub_mass]
    simp [left,right]
  have total : ((chosenItems xs s).sum : Int)+((chosenItems xs (fun v => !s v)).sum : Int) = xs.sum := by
    exact_mod_cast chosen_items_sum xs s
  simp only [margins,a,b,cap,hubMargin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact Prod.ext (by omega) (by omega)

theorem opposite_hub_profiles (xs : List Nat) (p : CutMargin) :
    p ∈ Profiles (hubNetwork xs) [0,1] oppositePins ↔
      ∃ ys, ys <+ xs ∧ p = hubMargin xs ys.sum := by
  constructor
  · rintro ⟨s,face,exact⟩
    have left : s 0 = true := face 0 (by simp)
    have right : s 1 = false := face 1 (by simp)
    exact ⟨chosenItems xs s,chosen_items_sublist xs s,exact.symm.trans (opposite_margin xs s left right)⟩
  · rintro ⟨ys,sub,rfl⟩
    obtain ⟨s,left,right,read⟩ := every_sublist_on_opposite_hubs sub
    refine ⟨s,?_,?_⟩
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact left
      · exact right
    · rw [opposite_margin xs s left right,read]

theorem same_hub_one_dominating_profile (xs : List Nat) :
    let p : CutMargin := (0,4*(xs.sum : Int)+2)
    p ∈ Profiles (hubNetwork xs) [0,1] (fun _ => false) ∧
      ∀ q ∈ Profiles (hubNetwork xs) [0,1] (fun _ => false), Dominates p q := by
  have identify (s : Nat → Bool) (left : s 0 = false) (right : s 1 = false) :
      margins (hubNetwork xs) s =
        (-2*((chosenItems xs s).sum : Int),4*(xs.sum : Int)+2-6*((chosenItems xs s).sum : Int)) := by
    have cap := equal_hubs_capacity xs s (left.trans right.symm)
    have same : (fun v => s v != s 0) = s := by funext v; simp [left]
    rw [same] at cap
    have a : mass (hubNetwork xs).1 s = 2*(chosenItems xs s).sum := by
      change mass (hubDemand xs) s = _
      rw [hub_mass]
      simp [left,right]
    have b : mass (hubNetwork xs).1 (fun v => !s v) = 2*(xs.sum+1)+2*(chosenItems xs (fun v => !s v)).sum := by
      change mass (hubDemand xs) (fun v => !s v) = _
      rw [hub_mass]
      simp only [left,right,Bool.not_false,ite_true]
      omega
    have total : ((chosenItems xs s).sum : Int)+((chosenItems xs (fun v => !s v)).sum : Int) = xs.sum := by
      exact_mod_cast chosen_items_sum xs s
    simp only [margins,a,b,cap,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact Prod.ext (by omega) (by omega)
  constructor
  · refine ⟨fun _ => false,fun _ _ => rfl,?_⟩
    rw [identify _ rfl rfl]
    simp [chosenItems]
  · rintro q ⟨s,face,rfl⟩
    rw [identify s (face 0 (by simp)) (face 1 (by simp))]
    change -2*((chosenItems xs s).sum : Int) ≤ 0 ∧
      4*(xs.sum : Int)+2-6*((chosenItems xs s).sum : Int) ≤ 4*(xs.sum : Int)+2
    omega

def powerLoads : Nat → List Nat
  | 0 => []
  | n+1 => (2^n)::powerLoads n

theorem power_loads_sum (n : Nat) : (powerLoads n).sum = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powerLoads,List.sum_cons,ih,pow_succ]
    have positive : 0 < 2^n := by positivity
    omega

theorem power_loads_sums (n total : Nat) : (∃ ys, ys <+ powerLoads n ∧ ys.sum = total) ↔ total < 2^n := by
  constructor
  · rintro ⟨ys,sub,rfl⟩
    have le := List.Sublist.sum_le_sum sub (fun z _ => Nat.zero_le z)
    rw [power_loads_sum] at le
    have positive : 0 < 2^n := by positivity
    omega
  · induction n generalizing total with
    | zero =>
      intro room
      have zero : total = 0 := by simpa using room
      exact ⟨[],List.nil_sublist _,zero.symm⟩
    | succ n ih =>
      intro room
      rw [pow_succ] at room
      by_cases h : total < 2^n
      · obtain ⟨ys,sub,eq⟩ := ih total h
        exact ⟨ys,sub.cons _,eq⟩
      · obtain ⟨ys,sub,eq⟩ := ih (total-2^n) (by omega)
        exact ⟨2^n::ys,sub.cons_cons _,by simpa only [List.sum_cons,eq] using Nat.add_sub_of_le (Nat.le_of_not_gt h)⟩

def listedMargins (n : Nat) : List CutMargin :=
  (List.range (2^n)).map (hubMargin (powerLoads n))

theorem listed_margins_exact (n : Nat) (p : CutMargin) :
    p ∈ listedMargins n ↔ p ∈ Profiles (hubNetwork (powerLoads n)) [0,1] oppositePins := by
  rw [opposite_hub_profiles,listedMargins,List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨ys,sub,eq⟩ := (power_loads_sums n k).mpr (List.mem_range.mp hk)
    exact ⟨ys,sub,by rw [eq]⟩
  · rintro ⟨ys,sub,rfl⟩
    exact ⟨ys.sum,List.mem_range.mpr ((power_loads_sums n ys.sum).mp ⟨ys,sub,rfl⟩),rfl⟩

theorem listed_margins_nodup (n : Nat) : (listedMargins n).Nodup := by
  apply List.nodup_range.map
  intro x y same
  have one := congrArg Prod.fst same
  change 1-((powerLoads n).sum : Int)+2*(x : Int) = 1-((powerLoads n).sum : Int)+2*(y : Int) at one
  omega

theorem distinct_hub_profiles_incomparable {xs : List Nat} {a b : CutMargin}
    (ha : a ∈ Profiles (hubNetwork xs) [0,1] oppositePins)
    (hb : b ∈ Profiles (hubNetwork xs) [0,1] oppositePins)
    (dominance : Dominates a b) : a = b := by
  obtain ⟨ys,_,rfl⟩ := (opposite_hub_profiles xs a).mp ha
  obtain ⟨zs,_,rfl⟩ := (opposite_hub_profiles xs b).mp hb
  obtain ⟨first,second⟩ := dominance
  simp only [hubMargin] at first second
  have same : ys.sum = zs.sum := by omega
  rw [same]

theorem opposite_hub_summary_lower_bound (n : Nat) (table : List CutMargin)
    (valid : ∀ r ∈ table, r ∈ Profiles (hubNetwork (powerLoads n)) [0,1] oppositePins)
    (covers : ∀ p ∈ Profiles (hubNetwork (powerLoads n)) [0,1] oppositePins,
      ∃ r ∈ table, Dominates r p) : 2^n ≤ table.length := by
  have sub : listedMargins n ⊆ table := by
    intro p hp
    have member := (listed_margins_exact n p).mp hp
    obtain ⟨r,hr,wins⟩ := covers p member
    exact distinct_hub_profiles_incomparable (valid r hr) member wins ▸ hr
  simpa only [listedMargins,List.length_map,List.length_range] using (listed_margins_nodup n).length_le_of_subset sub

private theorem power_loads_length (n : Nat) : (powerLoads n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powerLoads,ih]

private theorem power_load_bits (n : Nat) {x : Nat} (used : x ∈ powerLoads n) : (encNat x).length ≤ n := by
  induction n with
  | zero => simp [powerLoads] at used
  | succ n ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · rw [length_encNat_eq_size,Nat.size_pow]
    · exact (ih tail).trans (Nat.le_succ _)

theorem power_loads_quadratic_encoding (n : Nat) : (encList encNat (powerLoads n)).length ≤ n*(2*n+1) := by
  rw [length_encList]
  have bound : (((powerLoads n).map fun a => 2*(encNat a).length+1).sum) ≤
      (((powerLoads n).map fun _ => 2*n+1).sum) := by
    apply List.sum_le_sum
    intro x hx
    have bx := power_load_bits n hx
    omega
  exact bound.trans_eq (by simp [List.map_const',List.sum_replicate,power_loads_length,Nat.mul_comm])

theorem hub_profile_inputs_poly_size :
    ∃ p : Polynomial Nat, ∀ n, (encNetwork (hubNetwork (powerLoads n))).length ≤ p.eval n := by
  obtain ⟨p,hp⟩ := hub_network_poly.polyBounded_length.exists_polynomial
  let q : Polynomial Nat := Polynomial.X * (Polynomial.C 2*Polynomial.X+1)
  refine ⟨p.comp q,fun n => ?_⟩
  rw [Polynomial.eval_comp]
  apply (hp (powerLoads n)).trans
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro j _
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simpa [q] using power_loads_quadratic_encoding n

#print axioms opposite_hub_profiles
#print axioms same_hub_one_dominating_profile
#print axioms listed_margins_exact
#print axioms opposite_hub_summary_lower_bound
#print axioms power_loads_quadratic_encoding
#print axioms hub_profile_inputs_poly_size

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
