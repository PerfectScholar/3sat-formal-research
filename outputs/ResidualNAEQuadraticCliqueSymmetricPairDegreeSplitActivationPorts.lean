import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitBiasRead

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open ClassCounts

set_option maxHeartbeats 1600000

def role (i : Nat) (r : Fin 4) : Nat := if r = 0 then 0 else 3*i+r.val

theorem role_injective (i : Nat) : Function.Injective (role i) := by
  intro p q eq
  apply Fin.ext
  unfold role at eq
  split at eq <;> split at eq <;> omega

def blockStart (ws : List VertexWeight) (i : Nat) : Nat := (pairs ws).length+4*i

def inputLabels (xs : List Nat) : List Nat := 0::0::xs

theorem items_range (xs : List Nat) : (items xs).map Prod.fst = List.range (inputLabels xs).length := by
  simp only [items,inputLabels,indexed,List.map_map,Function.comp_def,List.zipIdx_map_snd,List.range_eq_range']

theorem items_item (xs : List Nat) {i : Nat} (hi : i < (items xs).length) :
    ∃ w, (items xs)[i] = (i,w) := by
  have h : ((items xs)[i]).1 = i := by
    have eq := congrArg (fun rs : List Nat => rs[i]?) (items_range xs)
    rw [List.getElem?_map,List.getElem?_eq_getElem hi] at eq
    have hi' : i < (inputLabels xs).length := by simpa [items,inputLabels,indexed] using hi
    rw [List.getElem?_eq_getElem (by simp [hi']),List.getElem_range] at eq
    exact Option.some.inj eq
  exact ⟨((items xs)[i]).2,Prod.ext h rfl⟩

private theorem ordered_pairs {ws : List VertexWeight} (sorted : ws.Pairwise (fun p q => p.1 < q.1))
    {pq : VertexWeight × VertexWeight} (hp : pq ∈ pairs ws) : pq.1.1 < pq.2.1 := by
  induction ws with
  | nil => simp [pairs,tails] at hp
  | cons p ps ih =>
    obtain ⟨head,ordered⟩ := List.pairwise_cons.mp sorted
    rw [pairs_cons] at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact head q hq
    · exact ih ordered h

theorem partition_proper (xs : List Nat) : ∀ r ∈ (fromPartition xs).2, r.1.1 ≠ r.1.2 := by
  intro r hr
  change r ∈ (pairs (items xs)).map rankBond ++ (items xs).flatMap localBonds at hr
  rcases List.mem_append.mp hr with dense | gadget
  · obtain ⟨pq,hp,rfl⟩ := List.mem_map.mp dense
    have ordered : (items xs).Pairwise (fun p q => p.1 < q.1) := by
      rw [← List.pairwise_map (f := Prod.fst),items_range,List.range_eq_range']
      exact List.pairwise_lt_range'
    have lt := ordered_pairs ordered hp
    change valueVertex pq.1.1 ≠ valueVertex pq.2.1
    unfold valueVertex
    omega
  · obtain ⟨p,_,used⟩ := List.mem_flatMap.mp gadget
    simp only [localBonds,List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;>
      simp only [valueVertex,plusVertex,minusVertex,ne_eq] <;> omega

private theorem local_length (ws : List VertexWeight) : (ws.flatMap localBonds).length = 4*ws.length := by
  induction ws with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons,List.length_append,localBonds,List.length_cons,List.length_nil,ih]; omega

theorem local_slot {ws : List VertexWeight} {i r : Nat} (iIn : i < ws.length)
    (rIn : r < 4) (atItem : ws[i] = (i,w)) :
    ((localBonds (i,w))[r]'(by simpa [localBonds] using rIn),blockStart ws i+r) ∈ (bondCoefficients ws).zipIdx := by
  let before := ws.take i
  let after := ws.drop (i+1)
  have list : ws = before++(i,w)::after := by
    have eq := List.take_append_drop i ws
    rw [List.drop_eq_getElem_cons (h := iIn),atItem] at eq
    exact eq.symm
  have lengthBefore : before.length = i := by simp [before,Nat.min_eq_left (Nat.le_of_lt iIn)]
  have shape : bondCoefficients ws = ((pairs ws).map rankBond ++ before.flatMap localBonds) ++
      localBonds (i,w) ++ after.flatMap localBonds := by
    unfold bondCoefficients
    have middle : ws.flatMap localBonds = before.flatMap localBonds++localBonds (i,w)++after.flatMap localBonds := by
      conv_lhs => rw [list]
      simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rw [middle]
    simp only [List.append_assoc]
  have beforeCount : ((pairs ws).map rankBond ++ before.flatMap localBonds).length = blockStart ws i := by
    rw [List.length_append,List.length_map,local_length,lengthBefore,blockStart]
  let chunk := localBonds (i,w)
  have hchunk : r < chunk.length := by simpa [chunk,localBonds] using rIn
  have seen : (chunk[r],blockStart ws i+r) ∈ chunk.zipIdx (blockStart ws i) := by
    apply List.mk_add_mem_zipIdx_iff_getElem?.mpr
    simp [List.getElem?_eq_getElem hchunk]
  rw [shape,List.zipIdx_append,List.zipIdx_append,List.mem_append,List.mem_append,beforeCount]
  exact .inl (.inr (by simpa only [Nat.zero_add] using seen))

def localPort (i : Nat) (j : Fin 4) : Coupling := (localBonds (i,0))[j.val]'(by simpa only [localBonds,List.length_cons,List.length_nil] using j.isLt)

theorem local_port_present (xs : List Nat) {i : Nat} (hi : i < (items xs).length) (j : Fin 4) :
    (localPort i j,blockStart (items xs) i+j.val) ∈ (fromPartition xs).2.zipIdx := by
  obtain ⟨w,eq⟩ := items_item xs hi
  exact local_slot (w := w) hi j.isLt eq

theorem role_member (xs : List Nat) {i : Nat} (hi : i < (items xs).length) (r : Fin 4) :
    role i r ∈ vertices (fromPartition xs) := by
  have v₀ := nodes_of_bond (m := fromPartition xs) (List.fst_mem_of_mem_zipIdx (local_port_present xs hi 0))
  have v₁ := nodes_of_bond (m := fromPartition xs) (List.fst_mem_of_mem_zipIdx (local_port_present xs hi 1))
  have v₂ := nodes_of_bond (m := fromPartition xs) (List.fst_mem_of_mem_zipIdx (local_port_present xs hi 2))
  fin_cases r
  · exact v₀.1
  · exact v₂.1
  · exact v₀.2
  · exact v₁.2

theorem local_room_inner (xs : List Nat) {i : Nat} (hi : i < (items xs).length) :
    2*blockStart (items xs) i+8 < span (fromPartition xs) := by
  have seen := List.mem_zipIdx_iff_getElem?.mp (local_port_present xs hi 3)
  have idx := (List.getElem?_eq_some_iff.mp seen).1
  unfold span
  change blockStart (items xs) i+3 < (fromPartition xs).2.length at idx
  omega

theorem local_room (xs : List Nat) {i : Nat} (hi : i < (items xs).length) :
    2*blockStart (items xs) i+7 < span (fromPartition xs) :=
  (by omega : 2*blockStart (items xs) i+7 ≤ 2*blockStart (items xs) i+8).trans_lt (local_room_inner xs hi)

#print axioms partition_proper
#print axioms local_port_present
#print axioms role_member
#print axioms local_room
#print axioms local_room_inner

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
