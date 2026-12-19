import ResidualNAEQuadraticCliqueNarrowBand

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover

open Cslib.Logic.PL
open scoped BigOperators

set_option maxHeartbeats 2600000

def absoluteMass (es : List Coupling) : Nat := (es.map (fun r => r.2.natAbs)).sum

private theorem count_by_key (ts : List Occurrence) (k : Key) :
    count ts k true + count ts k false = (ts.map Prod.fst).count k := by
  induction ts with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨key,sign⟩ := r
    by_cases h : key = k
    · subst key
      cases sign <;> simp [count] at ih ⊢ <;> omega
    · simp [count,h] at ih ⊢
      exact ih

theorem coalesced_mass (ts : List Occurrence) : absoluteMass (coalesce ts) ≤ ts.length := by
  let names := ts.map Prod.fst
  let keys := names.eraseDups
  let rows := keys.map (fun k => (k,weight ts k))
  have retained : absoluteMass (coalesce ts) ≤ absoluteMass rows :=
    List.Sublist.sum_le_sum (List.filter_sublist.map _) (fun _ _ => Nat.zero_le _)
  have perKey (k : Key) : (weight ts k).natAbs ≤ names.count k := by
    rw [← count_by_key]
    simpa [weight] using Int.natAbs_sub_le (count ts k true) (count ts k false)
  have keyCost : absoluteMass rows ≤ (keys.map names.count).sum := by
    simp only [absoluteMass,rows,List.map_map,Function.comp_def]
    exact List.sum_le_sum (fun k _ => perKey k)
  have finite (ks : List Key) (unique : ks.Nodup) :
      (ks.map names.count).sum = ∑ k ∈ ks.toFinset, names.count k := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨off,nd⟩ := List.nodup_cons.mp unique
      simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using off),ih nd]
  have total : (keys.map names.count).sum = ts.length := by
    rw [finite keys (List.nodup_eraseDups ..)]
    have same : keys.toFinset = names.toFinset := by ext k; simp [keys]
    rw [same,List.sum_toFinset_count_eq_length]
    simp [names]
  exact retained.trans (keyCost.trans total.le)

theorem occurrences_bound (f : CNF Nat) : (occurrences f).length ≤ 3*f.length := by
  have row_bound (r : Clause Nat) : (rowPairs r).length ≤ 3 := by
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ := r <;> simp [rowPairs]
  induction f with
  | nil => simp [occurrences]
  | cons r f ih =>
    have step := row_bound r
    simp only [occurrences,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

def vertexSum (ws : List VertexWeight) : Nat := (ws.map Prod.snd).sum

theorem weighted_mass_square (ws : List VertexWeight) :
    (absoluteMass (weightedRows ws) : ℚ) + (diagonal ws : ℚ) = (vertexSum ws : ℚ)^2 := by
  have cost : energyCost (fun _ => true) (weightedRows ws) = (absoluteMass (weightedRows ws) : ℚ) := by
    simp [energyCost,absoluteMass,weightedRows,List.map_map,Function.comp_def,couplingCost,product,
      spin,weightedRow,Int.natAbs_mul]
  have read : signed (fun _ => true) ws = (vertexSum ws : ℚ) := by
    simp [signed,vertexSum,spin,Function.comp_def]
  simpa only [cost,read] using weighted_square (fun _ => true) ws

private theorem compiler_mass {f : CNF Nat} {e : Energy} {ws : List VertexWeight}
    (compiled : compile f = some e) (shape : e.2.Perm (weightedRows ws)) :
    e.1 = -(f.length : Int) ∧ (absoluteMass (weightedRows ws) : ℚ) ≤ 3*(f.length : ℚ) := by
  have made : e = (-(f.length : Int),coalesce (occurrences f)) := by
    unfold compile at compiled
    split at compiled
    · exact (Option.some.inj compiled).symm
    · simp at compiled
  have countBound : absoluteMass e.2 ≤ 3*f.length := by
    rw [made]
    exact (coalesced_mass _).trans (occurrences_bound f)
  have massEq : absoluteMass e.2 = absoluteMass (weightedRows ws) := (shape.map _).sum_eq
  refine ⟨congrArg Prod.fst made,?_⟩
  rw [massEq] at countBound
  exact_mod_cast countBound

theorem compiler_concentration {f : CNF Nat} {e : Energy} {ws : List VertexWeight}
    (compiled : compile f = some e) (shape : e.2.Perm (weightedRows ws)) (sat : f.Satisfiable) :
    (vertexSum ws : ℚ)^2 ≤ 4*(diagonal ws : ℚ) := by
  obtain ⟨target,mass⟩ := compiler_mass compiled shape
  obtain ⟨a,model⟩ := sat
  have allowed := (compile_exact a compiled).2.mpr model
  have energyEq : energyCost a e.2 = energyCost a (weightedRows ws) := (shape.map _).sum_eq
  rw [energyEq] at allowed
  rw [target] at allowed
  simp only [Int.cast_neg,Int.cast_natCast] at allowed
  linarith only [allowed,weighted_square a ws,sq_nonneg (signed a ws),mass,weighted_mass_square ws]

private theorem band_diagonal {ws : List VertexWeight} (b : Nat)
    (band : ∀ r ∈ ws, b ≤ r.2 ∧ r.2 ≤ 2*b) :
    (diagonal ws : ℚ) ≤ 3*(b : ℚ)*(vertexSum ws : ℚ) - 2*(ws.length : ℚ)*(b : ℚ)^2 := by
  induction ws with
  | nil => simp [diagonal,vertexSum]
  | cons r rs ih =>
    obtain ⟨lo,hi⟩ := band r List.mem_cons_self
    have small : (b : ℚ) ≤ (r.2 : ℚ) := by exact_mod_cast lo
    have large : (r.2 : ℚ) ≤ 2*(b : ℚ) := by exact_mod_cast hi
    have product := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr large)
    have tail := ih (fun p hp => band p (List.mem_cons_of_mem _ hp))
    change ((r.2*r.2+diagonal rs : Nat) : ℚ) ≤ 3*(b : ℚ)*((r.2+vertexSum rs : Nat) : ℚ) -
      2*((rs.length+1 : Nat) : ℚ)*(b : ℚ)^2
    push_cast
    nlinarith only [product,tail]

theorem compiler_band_negative_slack {f : CNF Nat} {e : Energy} {ws : List VertexWeight} {b : Nat}
    (compiled : compile f = some e) (shape : e.2.Perm (weightedRows ws)) (enough : 5 ≤ ws.length)
    (positive : 0 < b) (band : ∀ r ∈ ws, b ≤ r.2 ∧ r.2 ≤ 2*b) :
    e.1+(diagonal ws : Int) < 0 := by
  obtain ⟨target,mass⟩ := compiler_mass compiled shape
  by_contra! budget
  rw [target] at budget
  have size : (f.length : ℚ) ≤ (diagonal ws : ℚ) := by
    exact_mod_cast (show (f.length : Int) ≤ (diagonal ws : Int) by omega)
  have necessary := weighted_mass_square ws
  have diagPos : (0 : ℚ) < diagonal ws := by
    obtain _ | ⟨r,rs⟩ := ws
    · simp at enough
    · have p := positive.trans_le (band r List.mem_cons_self).1
      have n : 0 < r.2*r.2+diagonal rs := Nat.add_pos_left (Nat.mul_pos p p) _
      exact_mod_cast n
  let n : ℚ := ws.length
  let s : ℚ := vertexSum ws
  let d : ℚ := diagonal ws
  have wide : (5 : ℚ) ≤ n := by
    change (5 : ℚ) ≤ (ws.length : ℚ)
    exact_mod_cast enough
  have scale := mul_le_mul_of_nonneg_left (band_diagonal b band) (show 0 ≤ 8*n by positivity)
  have ratio : 8*n*d ≤ 9*s^2 := by
    nlinarith only [scale,sq_nonneg (3*s-4*n*(b : ℚ))]
  have lengthBound := mul_le_mul_of_nonneg_right wide (show 0 ≤ 8*d by positivity)
  nlinarith only [ratio,lengthBound,necessary,diagPos,mass,size]

theorem compiler_band_unsat {f : CNF Nat} {e : Energy} {ws : List VertexWeight} {b : Nat}
    (compiled : compile f = some e) (shape : e.2.Perm (weightedRows ws)) (enough : 5 ≤ ws.length)
    (positive : 0 < b) (band : ∀ r ∈ ws, b ≤ r.2 ∧ r.2 ≤ 2*b) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have negative := compiler_band_negative_slack compiled shape enough positive band
  have negativeQ : (e.1 : ℚ)+(diagonal ws : ℚ) < 0 := by exact_mod_cast negative
  have allowed := (compile_exact a compiled).2.mpr model
  have energyEq : energyCost a e.2 = energyCost a (weightedRows ws) := (shape.map _).sum_eq
  rw [energyEq] at allowed
  linarith only [negativeQ,allowed,weighted_square a ws,sq_nonneg (signed a ws)]

theorem narrow_image_outside_compile (factor : Nat) {xs : List Nat} (enough : 3 ≤ xs.length)
    (f : CNF Nat) : compile f ≠ some (NarrowBand.narrowEnergy factor xs) := by
  intro compiled
  let b := NarrowBand.paddedBase factor xs
  let ws := indexed (NarrowBand.packed factor xs)
  have dominates : (NarrowBand.pad xs).sum < b := NarrowBand.pad_dominates factor xs
  have positive : 0 < b := Nat.zero_lt_of_lt dominates
  have large : 5 ≤ ws.length := by
    simp [ws,indexed,NarrowBand.packed,NarrowBand.shift]
    omega
  have band : ∀ p ∈ ws, b ≤ p.2 ∧ p.2 ≤ 2*b := by
    intro p seen
    have included : p.2 ∈ NarrowBand.packed factor xs := by
      simpa [ws,indexed,List.map_map,Function.comp_def] using List.mem_map_of_mem (f := Prod.snd) seen
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp included
    change b+d = p.2 at eq
    have below : d ≤ (NarrowBand.pad xs).sum := List.single_le_sum (fun n _ => Nat.zero_le n) d hd
    omega
  have negative := compiler_band_negative_slack compiled (List.Perm.refl (weightedRows ws)) large positive band
  change -(diagonal ws : Int)+(diagonal ws : Int) < 0 at negative
  omega

#print axioms coalesced_mass
#print axioms weighted_mass_square
#print axioms compiler_concentration
#print axioms compiler_band_negative_slack
#print axioms compiler_band_unsat
#print axioms narrow_image_outside_compile

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover
