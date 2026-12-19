import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangleIteration

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.ZeroDemand

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev G := encNetwork
private abbrev D := encDemand
private abbrev Ds := encDemands
private abbrev W := encWire
private abbrev Ws := encWires
private abbrev K := encKey

private theorem try_center_poly :
    ComputableInPolyTime (fun p : Network × Nat => eliminateClean p.2 p.1) (encPair G N) (encOption G) :=
  eliminate_clean_poly.comp ((snd G N).prod (fst G N))

private theorem next_center_poly : ComputableInPolyTime nextCenter G (encOption N) :=
  findWithInput (test := fun (q : Network) v => (eliminateClean v q).isSome)
    network_names_poly (optionIsSome try_center_poly)

theorem advance_poly : ComputableInPolyTime advance G G := by
  let fallback := optionGetDWithInput try_center_poly (fst G N)
  exact (optionElimWithInput (body := fun (q : Network) v => (eliminateClean v q).getD q)
    next_center_poly id' fallback).of_enc_eq (fun q => by
      unfold advance
      cases nextCenter q <;> rfl)

private theorem demand_row_bits {q : Network} {d : Nat × Nat} (h : d ∈ q.1) :
    (D d).length ≤ (G q).length :=
  (length_le_encList_of_mem D h).trans (length_le_encPair_left Ds Ws q)

private theorem wire_row_bits {q : Network} {w : Key × Nat} (h : w ∈ q.2) :
    (W w).length ≤ (G q).length :=
  (length_le_encList_of_mem W h).trans (length_le_encPair_right Ds Ws q)

private theorem input_label_bits {q : Network} {v : Nat} (h : v ∈ names q) :
    (N v).length ≤ (G q).length := by
  rcases List.mem_append.mp h with demand | wire
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp demand
    exact (length_le_encPair_left N N d).trans (demand_row_bits hd)
  · obtain ⟨w,hw,inside⟩ := List.mem_flatMap.mp wire
    have b := (length_le_encPair_left K N w).trans (wire_row_bits hw)
    rcases List.mem_cons.mp inside with rfl | rest
    · exact (length_le_encPair_left N N w.1).trans b
    · rcases List.mem_singleton.mp rest with rfl
      exact (length_le_encPair_right N N w.1).trans b

private theorem weight_from_bits {w L : Nat} (h : (N w).length ≤ L) : w ≤ 2^L := by
  rw [length_encNat_eq_size] at h
  exact (Nat.lt_size_self w).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h)

private theorem initial_weight (q : Network) : BoundedWeights q (2^(G q).length) := by
  constructor
  · intro d hd
    exact weight_from_bits ((length_le_encPair_right N N d).trans (demand_row_bits hd))
  · intro w hw
    exact weight_from_bits ((length_le_encPair_right K N w).trans (wire_row_bits hw))

private theorem input_counts (q : Network) :
    q.1.length ≤ (G q).length ∧ q.2.length ≤ (G q).length ∧ (names q).length ≤ 3*(G q).length := by
  have d : q.1.length ≤ (G q).length :=
    (length_le_length_encList D q.1).trans (length_le_encPair_left Ds Ws q)
  have w : q.2.length ≤ (G q).length :=
    (length_le_length_encList W q.2).trans (length_le_encPair_right Ds Ws q)
  refine ⟨d,w,?_⟩
  simp only [names,List.length_append,List.length_map,List.length_flatMap]
  have len : (q.2.map fun _ => 2).sum = 2*q.2.length := by
    simp [List.map_const',List.sum_replicate,Nat.mul_comm]
  change q.1.length+(q.2.map fun _ => 2).sum ≤ _
  rw [len]
  omega

private theorem encoded_weight_limit {q : Network} {i : Nat}
    (count : i ≤ (names q).length) {w : Nat}
    (fit : w ≤ 2^i*2^(G q).length) :
    (N w).length ≤ 4*(G q).length+1 := by
  rw [length_encNat_eq_size]
  have le := Nat.size_le_size fit
  rw [← pow_add,Nat.size_pow] at le
  have counts := (input_counts q).2.2
  omega

theorem encoded_state_bound_le {q state : Network} {i : Nat}
    (names_subset : names state ⊆ names q) (demand_count : state.1.length ≤ q.1.length)
    (wire_count : state.2.length ≤ q.2.length+3*i)
    (weight : BoundedWeights state (2^i*2^(G q).length)) (count : i ≤ (names q).length) :
    (G state).length ≤ 12*(G q).length*(20*(G q).length+11)+1 := by
  let L := (G q).length
  have ⟨d,w,ns⟩ := input_counts q
  have dCount : state.1.length ≤ L := demand_count.trans d
  have wCount : state.2.length ≤ 10*L := by
    have upper := wire_count
    change i ≤ (names q).length at count
    change state.2.length ≤ 10*(G q).length
    omega
  have dSize : ∀ p ∈ state.1, (D p).length ≤ 10*L+5 := by
    intro p hp
    have name : p.1 ∈ names state := List.mem_append_left _ (List.mem_map_of_mem hp)
    have a := input_label_bits (names_subset name)
    have b := encoded_weight_limit count (weight.1 p hp)
    rw [length_encPair]
    change 2*(N p.1).length+1+(N p.2).length ≤ 10*(G q).length+5
    omega
  have wSize : ∀ p ∈ state.2, (W p).length ≤ 10*L+5 := by
    intro p hp
    have name₁ : p.1.1 ∈ names state :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
    have name₂ : p.1.2 ∈ names state :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
    have a := input_label_bits (names_subset name₁)
    have b := input_label_bits (names_subset name₂)
    have c := encoded_weight_limit count (weight.2 p hp)
    rw [length_encPair]
    change 2*( (encPair N N) p.1).length+1+(N p.2).length ≤ _
    rw [length_encPair]
    change 2*(2*(N p.1.1).length+1+(N p.1.2).length)+1+(N p.2).length ≤ 10*(G q).length+5
    omega
  have dBits := (length_encList_le D state.1 dSize).trans (Nat.mul_le_mul_right _ dCount)
  have wBits := (length_encList_le W state.2 wSize).trans (Nat.mul_le_mul_right _ wCount)
  change (Ds state.1).length ≤ L*(2*(10*L+5)+1) at dBits
  change (Ws state.2).length ≤ (10*L)*(2*(10*L+5)+1) at wBits
  rw [length_encPair]
  change 2*(Ds state.1).length+1+(Ws state.2).length ≤ 12*L*(20*L+11)+1
  have same : 2*(10*L+5)+1 = 20*L+11 := by omega
  rw [same] at dBits wBits
  rw [show 12*L*(20*L+11)+1 = 2*(L*(20*L+11))+1+10*L*(20*L+11) by ring]
  omega

private theorem encoded_state_bound {q state : Network} {i : Nat}
    (h : LoopBounds q i state (2^(G q).length)) (count : i ≤ (names q).length) :
    (G state).length ≤ 12*(G q).length*(20*(G q).length+11)+1 :=
  encoded_state_bound_le h.names_subset h.demand_count.le h.wire_count h.weight count

theorem normalize_poly : ComputableInPolyTime normalize G G := by
  let count := (length_list N).comp network_names_poly
  have a : PolyBounded (fun q : Network => (G q).length) (fun q => 12*(G q).length) :=
    (PolyBounded.const 12).mul PolyBounded.self
  have b : PolyBounded (fun q : Network => (G q).length) (fun q => 20*(G q).length+11) :=
    ((PolyBounded.const 20).mul PolyBounded.self).add (PolyBounded.const 11)
  exact iterate count id' advance_poly ((a.mul b).add (.const 1)) (fun q i hi =>
    encoded_state_bound (iterate_bounds (initial_weight q) i) hi)

theorem normalize_controls :
    !(names (normalize ([(1,1),(2,1)], [((1,0),2),((0,3),1),((3,2),2)]))).contains 0 = true ∧
    !(names (normalize ([(1,1),(2,1)], [((1,0),2),((0,3),1),((3,2),2)]))).contains 3 = true ∧
    nextCenter (normalize ([(1,1),(2,1)], [((1,0),2),((0,3),1),((3,2),2)])) = none ∧
    nextCenter ([(1,1),(2,1),(3,1),(4,1)], [((0,1),1),((0,2),1),((0,3),1),((0,4),1)]) = none := by decide

#print axioms normalize_poly
#print axioms normalize_controls

end ZeroDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
